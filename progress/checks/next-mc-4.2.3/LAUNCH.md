# MC §4.2.3 launch

- Ultramath: `smy2m99m1`.
- Model: `moonshotai/kimi-k3.1-pro`, maximum reasoning.
- Limits: two members, 400 model steps each, 720 minutes, budget 1600.
- Exact allocated base: `6f70fd1947ce2c1362e5d619283a45923d0f8ede` on both worktrees.
- Direction A: `pr/pseudo-generating-model`; Simpson Proposition 9.9.3, solution sets and Smith.
- Direction B: `al/pseudo-generating-model`; Simpson's direct small generating set and recognition.
- Both require the missing cell/lifting approximation proofs, named PG data and model/generator
  APIs, canonical combinatorial packaging, and a nonempty-generator ordinary-import consumer.
- The launch record was written after allocating both branches at the stated base. The preparation
  commit `35b84ac975f` changes only programme records and is not the proof base.
- Disk at launch: 16 GiB available. No full verifier, push, PR, issue or comment is authorized.
