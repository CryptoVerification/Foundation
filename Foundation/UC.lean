module

public import Foundation.UC.Category
public import Foundation.UC.Channel
public import Foundation.UC.Integration

/-!
# Composable security for reactive protocols

Use `UC.Realizes` for a uniform statistical bound, `UC.Simulates` to retain a particular
simulator and `UC.Statistical` for negligible error across a family. The `Resource`
category packages statistical realization arrows and their composition functors.
Use `PPT.Secure` for uniform cell networks, `Shared.link` for joint state, and
`Activation.emulates_iff` for synchronous machines.
-/
