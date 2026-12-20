# Working on Aeneas

Aeneas translates Rust through Charon's LLBC into pure functions for proof assistants.
Start with [the walkthrough](documentation/getting-started.md) and
[the translation model](documentation/aeneas-overview.md).

## Compiler changes

- Use the Charon revision in `charon-pin`. Follow the [compiler guide](documentation/skills/aeneas-compiler-dev.instructions.md) for build commands, formatting and error reporting.
- Add a small Rust example under `tests/src/` for changes to translation. Follow the [test guide](tests/README.md) to regenerate and check the affected backend outputs. Fix the translator at the source and regenerate generated files.
- Check for partial output and unsupported declarations. A generated file alone does not establish that translation succeeded.
- Preserve the Lean build cache. Avoid `lake clean` and deleting `.lake/`.

## Lean proofs

- Use the [Lean backend notes](documentation/skills/aeneas-lean-core.instructions.md), [proof strategies](documentation/proof-strategies.md) and [worked examples](documentation/skills/proof-patterns.instructions.md).
- See the [tactic reference](documentation/tactics-reference.md) and [troubleshooting notes](documentation/tips-and-tricks.md) for proof development.
- Follow [the standard library modeling guide](documentation/std-models.md) for external functions. Document assumptions and check the axioms of completed proofs.

## Maintaining guidance

Edit the source files in [documentation/skills](documentation/skills/) directly.
The editor integrations use symlinks. After adding, renaming or removing a guide,
follow the [authoring instructions](documentation/skills/skill-file-authoring.instructions.md)
to refresh those links.
