MiniLang in Lean
================

This repository encodes *MiniLang*, a small language of numbers and strings,
in [Lean 4][lean], and proves its type safety (preservation and progress).
It is a companion to the Twelf tutorial: the same language, the same rules,
and the same proofs, so that you can learn Lean by comparing each file with
its Twelf counterpart in [twelf_tutorial][twelf_tutorial] and with the proofs
on paper.

| Repository | Contents |
|---|---|
| [typetheory_paper][paper_repo] | The paper ([PDF][paper_pdf]). Sections 1–6 define MiniLang and prove its type safety on paper; section 7 is the Twelf tutorial. |
| [typetheory_slides][tt_slides_repo] | Slides for sections 1–6 of the paper ([PDF][tt_slides_pdf]). |
| [twelf_slides][twelf_slides_repo] | Slides for the Twelf tutorial ([PDF][twelf_slides_pdf]). |
| [twelf_tutorial][twelf_tutorial] | The Twelf encoding of MiniLang and its proofs. |
| [minilang_rocq][minilang_rocq] | The same encoding and proofs in Rocq. |
| minilang_lean | **This repository**: the same encoding and proofs in Lean 4. |

New to type theory? Read sections 1–6 of [the paper][paper_pdf] first.
To check the proofs right away, jump to [Quick start](#quick-start).

> [!TIP]
> **Learn with Claude: `/walkthrough`.** If you use [Claude
> Code](https://claude.com/claude-code), Claude can take you through any proof
> here one step at a time: what each tactic does, the goals before and after
> it, and why the step is there. In the devcontainer, it also moves your
> editor's cursor to each step, so the Lean Infoview shows the same goals. To
> start:
>
> 1. Clone this repository, open it in VS Code, and choose **Reopen in
>    Container** (you need Docker and the
>    [Dev Containers](https://marketplace.visualstudio.com/items?itemName=ms-vscode-remote.remote-containers)
>    extension).
> 2. Open Claude: click the Claude button in VS Code (the Claude Code panel),
>    or run `claude` in VS Code's terminal.
> 3. Type `/walkthrough preservation`, or just `/walkthrough` to choose.
>
> Details are in [step 4 of the Quick start](#walkthrough).

Contents
--------

### Lean files
Read them in this order (the order of the imports in
[`MiniLang.lean`](MiniLang.lean)); each depends on the ones before it.

| File | Contents | Twelf counterpart |
|---|---|---|
| [`MiniLang/Syntax.lean`](MiniLang/Syntax.lean) | Expressions `Exp` and types `Typ` | `syntax.elf` |
| [`MiniLang/Typing.lean`](MiniLang/Typing.lean) | Typing contexts and the typing rules `HasType G e T` (T.1–T.6, plus `len`) | `typing.elf` |
| [`MiniLang/Evaluation.lean`](MiniLang/Evaluation.lean) | The primitive operations `Cadd`, `Ccat`, `Clen` and their `*_total` theorems, values, substitution, and the evaluation rules `Step` (D.1–D.8, plus `len`) | `evaluation.elf` |
| [`MiniLang/Preservation.lean`](MiniLang/Preservation.lean) | Weakening, the substitution lemma, and the preservation theorem | `preservation.elf` |
| [`MiniLang/Progress.lean`](MiniLang/Progress.lean) | Canonical forms and the progress theorem | `progress.elf` |
| [`Examples/TestTyping.lean`](Examples/TestTyping.lean) | Example typing derivations | `test_typing.elf` |
| [`Examples/ProgressTesting.lean`](Examples/ProgressTesting.lean) | Example evaluation steps and uses of progress | `progress_testing.elf` |
| [`Examples/LetTesting.lean`](Examples/LetTesting.lean) | Typing, substitution and evaluation of a `let` expression | `let_testing.elf` |

Each rule is a constructor of its judgment, so rule names read like the
Twelf ones: Twelf's `of/add` is `HasType.add` here, `step/letV` is
`Step.letV`, and `cadd/z` is `Cadd.z`. Doc comments mark each rule with its
label in the paper (`T.4`, `D.8`, …).

### How the Lean encoding differs from the Twelf one
Comments in each file point out the differences as they come up. In short:

* **Variables.** Twelf encodes `let` with higher-order abstract syntax:
  the body of a `let` is an LF function, so Twelf provides variables,
  substitution and the typing context. Lean does not allow that encoding,
  so variables here are names (`.var "x"`), substitution is a function
  (`subst`), and the typing judgment carries an explicit context `G`,
  as in the paper.
* **More lemmas.** As a result, preservation needs a substitution lemma,
  which in turn needs weakening. In Twelf, the `step/letV` case is one line.
  Progress needs canonical-forms lemmas, which Twelf's coverage checker
  handles implicitly.
* **No output factoring.** Twelf can't case-split on the result of an
  inductive call inside a clause, so `progress.elf` has helper lemmas
  (`progress-add`, …). In Lean, the proof simply `cases` on the induction
  hypotheses.
* **Theorems are propositions.** A Twelf proof is a relation that Twelf checks
  is a total function, and you can run it (`%solve`). A Lean proof is checked
  by the kernel and states a `∀ …, ∃ …` directly, but you can't run a proof
  of a `Prop` to compute its answer.
* **Names.** Lean's convention is `UpperCamelCase` for types and
  propositions, so the judgments are `HasType`, `Step`, `Value` and
  `NotStuck`. The types are `num` and `str`, as in the paper (`syntax.elf`
  calls the second one `string`). Numbers are Lean's `Nat`, and strings are
  `List Chr`.

The core proofs use no tactics that need axioms: `#print axioms preservation`
reports that it does not depend on any axioms.

### Exercises
* [`Exercises/NumSubtype/`](Exercises/NumSubtype): the subtyping exercise from
  the "More Exercises" slide of [`twelf_slides.pdf`][twelf_slides_pdf]:
  add reflexive and transitive subtyping rules and a subsumption rule for a
  small language of numbers, then prove that `0` has type `num`.
  Start from [`Starter.lean`](Exercises/NumSubtype/Starter.lean) and replace
  its `sorry`; a solution is in
  [`Solution.lean`](Exercises/NumSubtype/Solution.lean).
  It is self-contained and doesn't use the MiniLang files.

More things to try with the MiniLang files:
* Prove that evaluation is deterministic:
  `Step e e1 → Step e e2 → e1 = e2`. (You'll first need a lemma that values
  don't step.)
* Add a new expression form, such as a string-equality test. As in Twelf, this
  touches every layer: a constructor in `Syntax.lean`, a typing rule,
  evaluation rules, and new cases in the preservation and progress proofs.
  Lean reports each case that is now missing.

Quick start
-----------
All you need is [Docker](https://docs.docker.com/get-docker/).
(To work in VS Code instead, see step 3; to have Claude guide you through a
proof, step 4.)

**1. Check every proof.**

```sh
git clone https://github.com/jgaltidor/minilang_lean.git
cd minilang_lean
docker build -t minilang-lean .
docker run --rm -v "$PWD":/workdir minilang-lean
```

The last line printed should be

```
lean-check: all files OK (25 theorems checked; none uses sorry, 0 use standard axioms)
```

The build also prints a warning that the exercise starter uses `sorry`;
that is expected.
[`check.sh`](check.sh) builds every module with Lake, then runs
`#print axioms` on every `theorem`. A theorem that depends on `sorry` is not a
proof, so the script fails if it finds one (or an axiom other than Lean's
standard `propext`, `Quot.sound` and `Classical.choice`). The exercise starter
is the only exception: it is built but meant to use `sorry` until you solve it.
If Lean rejects anything, the script prints `lean-check: FAILED` and exits
with status 1. After editing a `.lean` file, rerun just the `docker run` line.

Lean has native builds for `linux/amd64` and `linux/arm64`, so the image runs
natively on Apple Silicon.

**2. See Lean reject a broken proof.** In
[`MiniLang/Preservation.lean`](MiniLang/Preservation.lean), delete the last
case of the proof of `preservation` (the four lines starting with
`| letV _ =>`, just before `end MiniLang`) and rerun the `docker run` command.
Like Twelf's coverage checker, Lean names the case you removed:

```
error: MiniLang/Preservation.lean:164:4: Alternative `letV` has not been provided
...
lean-check: FAILED
```

Run `git checkout MiniLang/Preservation.lean` to restore the file.
[Stepping through the proofs](docs/stepping-through-proofs.md#try-it-on-a-broken-proof)
shows how to see the goal the deleted case had to prove.

**3. Use VS Code (optional).** With the
[Dev Containers](https://marketplace.visualstudio.com/items?itemName=ms-vscode-remote.remote-containers)
extension, open the folder and choose **Reopen in Container**.
The first time, this builds the image, which takes a few minutes.

1. When the container is first created, it builds every module (the terminal
   shows `lake build` running), so files open quickly once that finishes.
   To check all proofs, press <kbd>Cmd</kbd>/<kbd>Ctrl</kbd>+<kbd>Shift</kbd>+<kbd>B</kbd>
   to run the build task **Lean: check all proofs**, which runs `check.sh`;
   errors appear in the Problems tab.
2. Open [`MiniLang/Preservation.lean`](MiniLang/Preservation.lean). The Lean
   extension checks the file as you type. Put the cursor on a line of a proof,
   and the **Lean Infoview** panel shows the hypotheses and the goal at that
   point: at the end of a tactic, the goals after it; at the start of a
   line, the goals before it. (If the Infoview isn't open, press
   <kbd>Ctrl</kbd>/<kbd>Cmd</kbd>+<kbd>Shift</kbd>+<kbd>Enter</kbd>.)
   [Stepping through the proofs](docs/stepping-through-proofs.md) explains
   the Infoview, with pictures, and how to do this outside the devcontainer
   (VS Code, Emacs or Neovim).

<a id="walkthrough"></a>**4. Let Claude walk you through a proof (optional).** The repository
includes a [Claude Code](https://claude.com/claude-code) skill,
[`/walkthrough`](.claude/skills/walkthrough/SKILL.md), in which Claude guides
you through a proof one step at a time: the tactic, the goals before and
after it, why the step is there, and which paper rule and Twelf clause it
corresponds to. It's easiest in the devcontainer (step 3), which installs
Claude Code and Lean:

1. Open Claude in the container: click the Claude button in VS Code, which
   opens the Claude Code panel, or run `claude` in VS Code's terminal
   (<kbd>Ctrl</kbd>+<kbd>&#96;</kbd>). The first time, it asks you to log in;
   the login is kept in a Docker volume, so you won't be asked again when the
   container is rebuilt.
2. Type `/walkthrough` and Claude asks which proof you'd like and what you
   already know, or name a proof: `/walkthrough preservation`,
   `/walkthrough D2`. You can also just ask, say, "walk me through the proof
   of progress".
3. Say "next" to go on, or ask about anything along the way. At each step,
   Claude moves your editor's cursor to the end of the tactic it's explaining
   (when it runs in VS Code), so the Infoview shows the same goals.

**What's clickable.** Locations that Claude writes, such as
`MiniLang/Preservation.lean:144`, are links: click one in the Claude Code
panel, or <kbd>Ctrl</kbd>+click it (<kbd>Cmd</kbd>+click on a Mac) in the
terminal, to open the file at that line, for example to go back to an earlier
step. Claude moves your cursor without asking; tell it if you'd rather it
didn't. The Infoview it mentions is the panel beside the editor.

Outside the devcontainer, you need Claude Code and the `minilang-lean` image
from step 1 (or Lean itself); run `claude` in the repository's folder.

Claude gets the goals from Lean with
[`tools/proof-states.sh`](tools/proof-states.sh), never from memory. You can
run it yourself: `tools/proof-states.sh MiniLang/Preservation.lean preservation`
prints the goals before and after each tactic of that proof. It uses `lake`
if it's installed and the `minilang-lean` image if not.

**Next steps:** read the Lean files in order alongside their Twelf
counterparts and the [paper][paper_pdf], then try the
[exercises](#exercises).

Running Lean
------------
The pinned toolchain is in [`Dockerfile`](Dockerfile): a digest-pinned
Ubuntu image with a pinned release of [elan][elan] (Lean's toolchain manager),
which installs the Lean version named in [`lean-toolchain`](lean-toolchain).
The project uses no libraries beyond Lean's own, so it builds in seconds.
GitHub Actions runs `check.sh` in that image on every push and pull request
([`.github/workflows/check.yml`](.github/workflows/check.yml)), and checks
that `tools/proof-states.sh` still prints proof states.
The [`.devcontainer/`](.devcontainer) folder opens the same image in VS Code
with the [Lean 4](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)
extension. The image installs `tzdata`, since the Lean language server
fails to start without `/etc/localtime`. The devcontainer also installs Claude Code (the VS Code extension and the
`claude` CLI), whose login and settings persist in a Docker volume, and the
GitHub Actions extension for editing the CI workflow.

With elan installed locally, run `./check.sh`, or `lake build` to build only;
elan downloads the Lean version in `lean-toolchain` the first time.
`lake build MiniLang.Progress` builds one module and the modules it imports.

License
-------
Released under the MIT License; see [LICENSE](LICENSE).


[lean]: https://lean-lang.org/
[elan]: https://github.com/leanprover/elan
[twelf_tutorial]: https://github.com/jgaltidor/twelf_tutorial
[minilang_rocq]: https://github.com/jgaltidor/minilang_rocq
[paper_repo]: https://github.com/jgaltidor/typetheory_paper
[paper_pdf]: https://jgaltidor.github.io/typetheory_paper/typetheory_paper.pdf
[tt_slides_repo]: https://github.com/jgaltidor/typetheory_slides
[twelf_slides_repo]: https://github.com/jgaltidor/twelf_slides
[tt_slides_pdf]: https://jgaltidor.github.io/typetheory_slides/typetheory_slides.pdf
[twelf_slides_pdf]: https://jgaltidor.github.io/twelf_slides/twelf_slides.pdf
