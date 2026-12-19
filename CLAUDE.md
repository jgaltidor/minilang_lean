# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

A Lean 4 encoding of *MiniLang*, a small language of numbers and strings, with machine-checked proofs of type safety (preservation and progress). It is a companion to twelf_tutorial, meant for learning Lean by comparing each file with its Twelf counterpart. The language is defined in the paper (rules T.1–T.6 and D.1–D.8); `len` is an extra operation from the Twelf encoding.

## Related repositories

This repo is self-contained: everything needed to build, check, and change it is here. Look at the other repos only for the purposes below, and read them from their local clones (all under `~/Documents/mywork/repos/` on the maintainer's machine; other users may not have them, so fetch a file from GitHub if needed):

- **twelf_tutorial** (github.com/jgaltidor/twelf_tutorial): the Twelf encoding this one follows. Each file's comments name its Twelf counterpart (`syntax.elf`, `preservation.elf`, ...); read it when writing or checking those comparisons.
- **typetheory_paper** (github.com/jgaltidor/typetheory_paper): the paper that defines MiniLang. Rules T.1–T.6 are in `figures/type_rules.tex`, D.1–D.8 in `figures/eval_rules.tex`.
- **minilang_rocq** (github.com/jgaltidor/minilang_rocq): the same encoding in Rocq.

The three encodings are kept parallel: same rules, same proof structure, same examples, unless a difference is the point (and then a comment says so). Work on this repo alone; if a change here alters MiniLang itself (its rules, the proof structure, the examples or the exercise), don't edit the other repos, but tell the user which of them need a matching change.

## Checking the proofs

`./check.sh` runs `lake build` (default targets: the `MiniLang`, `Examples` and `Exercises` libraries) and then `#print axioms` on every `theorem` in `MiniLang/`, `Examples/` and the exercise solution, failing if any depends on `sorryAx` or on an axiom other than `propext`, `Quot.sound`, `Classical.choice`. Currently none uses any axiom at all; keep it that way in the core files where practical (`simp`/`simpa` tend to pull in `propext`, which is why the proofs use `rw [ite_eq_left h]` etc.). The exercise starter is built but deliberately uses `sorry`. Lean isn't installed on the host; there, use the pinned image (inside the devcontainer, `lake` is on the `PATH`, so run `./check.sh` directly):

```sh
docker build -t minilang-lean .
docker run --rm -v "$PWD":/workdir minilang-lean   # runs ./check.sh
```

The image is a digest-pinned Ubuntu 24.04 plus elan (pinned release) and the toolchain in `lean-toolchain` (currently `v4.37.1`). It is multi-arch (native on Apple Silicon) and runs as root. It installs `tzdata` because the Lean language server's watchdog reads `/etc/localtime` at startup and exits without it. The devcontainer runs `lake build` in `postCreateCommand` (beside the Claude Code install, so either can fail alone), so files open with their imports already built. No Mathlib or other dependencies: keep it that way so builds stay fast. In Lean 4.37, `if_pos`/`if_neg` are deprecated in favour of `ite_eq_left`/`ite_eq_right`. When bumping `lean-toolchain`, rebuild the image and fix any deprecations; the build should have no warnings except the starter's `sorry`.

The README's Quick start quotes `check.sh`'s success line ("25 theorems checked") and the error from deleting the `letV` case of `preservation` (`MiniLang/Preservation.lean:164:4` in the edited file). If a change alters them, regenerate them with the image (on a scratch copy for the broken proof) rather than editing by hand.

## Layout and conventions

- `MiniLang.lean` imports the core modules in dependency order: `Syntax` → `Typing` → `Evaluation` → `Preservation` → `Progress`, all in `namespace MiniLang`. `Examples/*.lean` are in `namespace MiniLang.Examples`; each exercise file has its own namespace (`NumSubtype.Starter`, `NumSubtype.Solution`), since both declare `Typ`, `HasType`, etc. The `Examples` and `Exercises` libraries use `globs`, so every file under them is built without a root file. `check.sh` finds each file's namespace from its first `namespace` line.
- Variables are names (`String`), not HOAS: Lean rejects `Exp → Exp` arguments. `subst` is not capture-avoiding and is only correct for closed `v`; that's enough because `Step.letV` substitutes only values. Preservation therefore needs `weakening` (via `IncludedIn`) and `substitution`; progress needs canonical forms. Comments explain what Twelf does instead; keep those comparisons accurate when editing.
- Judgments are `UpperCamelCase` (`HasType`, `Step`, `Value`, `NotStuck`, `Cadd`), and each rule is a constructor, so names mirror Twelf (`of/add` → `HasType.add`, `step/letV` → `Step.letV`, `cadd/z` → `Cadd.z`). Each rule's doc comment gives its paper label. Types are `num`/`str` (the paper's names), numbers `Nat`, strings `List Chr`. The exercise's subtyping relation is `IsSubtype` because `Subtype` is a core Lean name.
- Proofs mirror the Twelf case structure, with a comment per case naming the Twelf clause or factoring lemma. Prefer explicit, readable tactic scripts over heavy automation: this is teaching material. Note that `induction` on a derivation whose context is `[]` needs `generalize hG : ([] : Ctx) = G at ht`, and Lean then puts `hG` after the other arguments of the induction hypotheses (`ih1 hs1 hG`).
- `docs/stepping-through-proofs.md` explains following a proof in the Lean Infoview (in and outside the devcontainer) and in Emacs/Neovim. Its key bindings and Infoview description come from the Lean 4 extension v0.0.246 (`package.json`, `manual/manual.md`); `docs/images/vscode-lean4/` holds that release's `infoview-overview.png` and its ∀-menu icon (Apache-2.0, recoloured grey; attribution in its README). Recheck them if the extension changes.
- `tools/proof-states.sh FILE [NAME]` prints the goals before and after each tactic of a proof, using `lake` or, without it, the `minilang-lean` image. It runs `tools/ProofStates.lean` (`lake env lean --run`), which elaborates the file with info trees on (with `Elab.async` off) and reads each tactic's `goalsBefore`/`goalsAfter`, as the Infoview does; it skips wrapper syntax (tactic sequences, `·`) and prints "after" only for tactics with no tactics inside. It isn't part of any Lake library, so `lake build` and `check.sh` don't touch it, but it uses Lean's internal API (`IO.processCommands`, `InfoTree.visitM`, `ContextInfo.runMetaM`), so check it when bumping `lean-toolchain`. It also prints, for each state, the cursor position (1-based `LINE:COLUMN`) at which the Infoview shows it. The `/walkthrough` skill (`.claude/skills/walkthrough/SKILL.md`) uses it to guide a learner through a proof with the real goals, and, when `code` (VS Code's remote CLI, available in the devcontainer from the terminal and from the Claude Code panel) is available, runs `code -g FILE:LINE:COLUMN` to move the learner's cursor there; README Quick start step 4 describes both. It writes locations as Markdown links (`[FILE:LINE](FILE#LLINE)`) when `CLAUDE_CODE_ENTRYPOINT` is `claude-vscode` (the Claude Code panel, which makes only those clickable) and as plain `FILE:LINE` otherwise (VS Code's terminal links those).
- Near the top, the README has a `> [!TIP]` box ("Learn with Claude: `/walkthrough`") so readers notice the walkthrough early; it links to the Quick start's walkthrough step through the `<a id="walkthrough">` anchor on that step. If the step's number, the devcontainer setup or the skill's behaviour changes, update both. The READMEs of typetheory_paper, typetheory_slides and twelf_slides also link to that anchor (`#walkthrough`), so don't rename it.
- For readers without Claude, `D2` in `Examples/TestTyping.lean` explains in comments how to read a tactic proof (backward, from the goal), giving the goal at each point, and `cadd_total` in `MiniLang/Evaluation.lean` (the first tactic proof in reading order) points to it and comments its steps the same way. The "How a tactic proof works" section of `docs/stepping-through-proofs.md` copies `D2` word for word; keep them in sync.
- `.vscode/tasks.json` defines the default build task "Lean: check all proofs" with a problem matcher for Lake's `error: file:line:col: message` lines.
- CI (`.github/workflows/check.yml`) builds the image and runs `check.sh` on every push and pull request, then checks that `tools/proof-states.sh` prints the `letV` goal of `preservation`; Dependabot bumps the SHA-pinned actions monthly.
