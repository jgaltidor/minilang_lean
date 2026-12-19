# Stepping through the proofs

You'll learn the most from these files by watching the goal change as each
tactic runs. Lean doesn't step through a file the way CoqIDE or Proof General
do: it checks the whole file as you type, and the **Lean Infoview** shows the
proof state wherever you put the cursor. Moving the cursor down a proof, line
by line, is the same as stepping through it.

There are two ways to do this:

* [In VS Code, in the devcontainer](#in-vs-code-in-the-devcontainer). Nothing
  to install except Docker, VS Code and its Dev Containers extension.
* [Outside the devcontainer](#outside-the-devcontainer). Install Lean on your
  machine, then use VS Code, Emacs or Neovim.

Either way, [try it on a broken proof](#try-it-on-a-broken-proof) at the end.

To have Claude Code explain each step as you go, type `/walkthrough` in
`claude` (step 4 of the [Quick start](../README.md#quick-start)). Run in
VS Code's terminal, Claude moves your cursor to each step it explains, and
the Infoview shows its goals.
`tools/proof-states.sh MiniLang/Preservation.lean preservation` prints the
goals before and after each tactic of a proof at once, in a terminal.

## How a tactic proof works

A tactic proof works **backward**, from what you want to prove toward what
you can assume; this is also called goal-directed reasoning. Each goal in
the Infoview has two parts:

* the **goal**, after `⊢`: what is left to prove;
* the **hypotheses**, above it: what you may assume, because the statement
  assumes it (for `preservation`, that `e` has type `T` and that `e` steps
  to `e'`) or because an earlier step established it.

Each tactic either proves the goal outright or replaces it with goals that
are easier to prove, and the proof is complete when no goals are left.
`apply` shows this most clearly. Here is the proof of `D2` in
[`Examples/TestTyping.lean`](../Examples/TestTyping.lean), whose comments give
the goal at each point:

```lean
theorem D2 : HasType [] (.add (.enat 1) (.enat 0)) .num := by
  -- Goal: HasType [] (.add (.enat 1) (.enat 0)) .num
  apply HasType.add
  -- `apply HasType.add` matched the conclusion of rule `HasType.add` (T.4)
  -- against the goal and left one goal per premise of the rule:
  --   HasType [] (.enat 1) .num
  --   HasType [] (.enat 0) .num
  · exact HasType.nat  -- T.1, which has no premises: this goal is done
  · exact HasType.nat  -- likewise; no goals are left
```

`apply HasType.add` matches the conclusion of the typing rule `HasType.add`
(T.4) against the goal and replaces the goal with the rule's premises: that
each operand has type `num`. Each `exact HasType.nat` (T.1) proves one of
them outright; that rule has no premises, so no goals are left. Together,
these tactics build the same derivation tree as on paper, but from the
bottom up: from the conclusion toward the axioms at the leaves.

Other tactics fit the same picture: `intro` turns an assumption in the goal
(`A → B`) into a hypothesis and leaves `B` to prove; `induction` and `cases`
split the goal into one goal per case, each with the hypotheses of its case.

## In VS Code, in the devcontainer

The devcontainer installs the
[Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4),
and its image includes the Lean toolchain, so it works with no setup.

1. Open the repository in VS Code and choose **Reopen in Container** (see
   step 3 of the [Quick start](../README.md#quick-start)). The first time,
   wait for `lake build` to finish in the terminal.
2. Open a file, say [`MiniLang/Preservation.lean`](../MiniLang/Preservation.lean).
   The Infoview opens beside the editor. If it doesn't, press
   <kbd>Ctrl</kbd>+<kbd>Shift</kbd>+<kbd>Enter</kbd>
   (<kbd>Cmd</kbd>+<kbd>Shift</kbd>+<kbd>Enter</kbd> on macOS), or run
   **Lean 4: InfoView: Toggle InfoView** from the Command Palette.
3. Put the cursor in a proof (after `:= by`) and move it down a line at a
   time. The Infoview's **Tactic state** shows the hypotheses and goal(s) at
   the cursor:
   * at the **end** of a tactic, the goals **after** it ran;
   * at the **start** of a line, before its first character, the goals
     **before** that line's tactic.

   So to "step forward", press <kbd>↓</kbd> and then <kbd>End</kbd>. The
   parts of a goal that a tactic changes are highlighted, in red for what it
   removes and green for what it adds.

### What you see

This screenshot from the Lean 4 extension's own manual labels the parts of
the Infoview:

![The Lean Infoview, with numbered labels](images/vscode-lean4/infoview-overview.png)

1. The Infoview's tab. It's a separate panel: drag it wherever you like.
2. **Copy to comment**: pastes the current state into the file as a comment.
3. **Pin**: keeps this state on screen while you move the cursor elsewhere,
   to compare two points of a proof.
4. **Pause**: freezes the Infoview while you edit.
5. **Refresh**.
6. **Pause "All Messages"**.
7. **Tactic state**: the goals at the cursor. Each goal starts with its case
   name (`case add`, `case elet.letV`, ...), then the hypotheses, then the
   goal after `⊢`. Names with a `✝`, like `e1✝`, were made up by Lean; you
   can't refer to them in the proof unless you name them, for example in the
   `| add h1 h2 ih1 ih2 =>` of an `induction ... with`.
8. **All Messages**: every error, warning and `#eval` output in the file.
   Errors are also underlined in the editor and listed in the Problems tab.

The <img src="images/vscode-lean4/lean-menu.svg" width="16" alt="∀"> (**∀**)
button at the top right of the editor opens the extension's menu: toggle the
Infoview, restart the file (<kbd>Ctrl</kbd>/<kbd>Cmd</kbd>+<kbd>Shift</kbd>+<kbd>X</kbd>)
or the server, and the extension's documentation. A double check mark in the
editor's left margin marks each theorem that is proved with no `sorry`. (The
icon and screenshot come from the Lean 4 extension; see
[their licence](images/vscode-lean4/README.md).)

### If it doesn't work

* **"Imports are out of date and must be rebuilt"**, or an error on the
  `import` line: the modules this file imports were changed or never built.
  Run the build task (<kbd>Ctrl</kbd>/<kbd>Cmd</kbd>+<kbd>Shift</kbd>+<kbd>B</kbd>),
  then **Restart File** (<kbd>Ctrl</kbd>/<kbd>Cmd</kbd>+<kbd>Shift</kbd>+<kbd>X</kbd>).
  The editor checks the open file itself but uses the built versions of the
  files it imports, so after editing, say, `Typing.lean`, rebuild before
  looking at `Preservation.lean`.
* **The Infoview stays empty or says the server isn't running**: run
  **Lean 4: Server: Restart Server** from the Command Palette.

## Outside the devcontainer

Lean isn't needed on your machine for the devcontainer or for `check.sh` in
Docker, but you can install it to look at the proofs in an editor you run
locally. Lean's version manager, [elan](https://github.com/leanprover/elan),
installs the version named in [`lean-toolchain`](../lean-toolchain) the first
time you build:

```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh   # or see elan's README
lake build
```

Then pick an editor:

* **VS Code.** Install the
  [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)
  (its setup guide can also install elan for you) and open the repository's
  folder. Everything in [the section above](#in-vs-code-in-the-devcontainer)
  then applies.
* **Emacs**, with [lean4-mode](https://github.com/leanprover-community/lean4-mode),
  or **Neovim**, with [lean.nvim](https://github.com/Julian/lean.nvim). Both
  show the goals at the cursor in a side window, like the Infoview.

## Try it on a broken proof

The [Quick start](../README.md#quick-start) shows that if you delete the
`letV` case of `preservation`, Lean names the missing case:
"Alternative `letV` has not been provided". To see the goal that case has to
prove, delete only its last line instead:

1. In [`MiniLang/Preservation.lean`](../MiniLang/Preservation.lean), delete
   `exact substitution h2 h1`, the last line of `preservation`. Lean
   underlines the `=>` of `| letV _ =>` with the error "unsolved goals",
   and the error message (hover over it, or see **All Messages**) lists the
   goal that's left.
2. Put the cursor at the end of the `cases hG` line above it. The Infoview
   shows the goal `HasType [] (subst x✝ e1✝ e2✝) T2✝`, with the hypotheses
   `h1 : HasType [] e1✝ T1✝` and `h2 : HasType [(x✝, T1✝)] e2✝ T2✝` that the
   deleted line passes to the substitution lemma.
3. Type the line back in, and watch the Infoview say "No goals" and the
   check mark return; or run `git checkout MiniLang/Preservation.lean`.
