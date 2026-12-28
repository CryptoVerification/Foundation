module

public import Foundation.Probability.Bits
public import Foundation.Probability.Guessing
public import Foundation.Probability.Query.Monitor
public import Foundation.Probability.Relation
public import Foundation.Probability.Secrecy

/-!
# Probability

Use `Foundation.Probability.Kernel` for discrete kernels and expectations,
`Stoch` for the Markov category and `InputIndependent` for exact secrecy.
Use `Coupling` to pair two draws and `RelLift` to transport relations between their laws.
Use `Query` to describe adaptive requests with private randomness. Binary guessing experiments
are channels in `Stoch`.
For the connection to measurable kernels, import `Foundation.Probability.Measurable`.
-/
