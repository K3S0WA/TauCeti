# MC §3.2.2 Direction A — integration check

The full Direction A diff through `5e849e602535bc3f7df6d614cf9fb10aee5d00ef` is integrated as
`e3f82f66447adde615cf142024a6f2c68e3d5641`. The integrated `TauCeti/` tree is exactly the
accepted candidate tree, with `HomotopyColimitsOpposite.lean`, `HomotopySquare.lean` and
`HomotopySquareConsumer.lean` SHA-256 `58d80ff9…b531`, `be50341c…b5a1` and
`95740f79…fdf9`. The ordinary named integrated **4,532-job** build, all three integrated
warning-fatal source replays, and the integrated ordinary-import API replay with **49** allowed
axiom reports and both canonical-localization consumers passed.

The first integrated `--wfail` attempt was stopped by pre-existing Mathlib bibliography warnings
while replaying dependencies; it is preserved as
`mc-3.2.2-integrated-build-wfail-dependency-warnings.log`. No TauCeti error occurred. The
candidate had already passed its own three-module `--wfail` build. MISTAKES.md entry 281 records
the corrected integration scope. This is local integration evidence, not full verification or
external CI.
