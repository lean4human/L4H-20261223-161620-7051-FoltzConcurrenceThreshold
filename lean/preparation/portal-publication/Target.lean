import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable def foltzU (n : ℕ) : ℝ := 2 * (n : ℝ) * (n + 1)

noncomputable def foltzX (n : ℕ) : ℝ := foltzU n / (foltzU n + 1)

noncomputable def foltzC (n k : ℕ) : ℝ :=
  2 * foltzX n ^ k / (1 + foltzX n ^ (2 * k))

def foltzFirst (n a : ℕ) : Prop :=
  IsLeast {k : ℕ | foltzC n k < 1 / 2} a

noncomputable def foltzL : ℝ := Real.log (2 + Real.sqrt 3)

noncomputable def foltzExact (n : ℕ) : ℕ :=
  ⌊foltzL / Real.log (1 + 1 / foltzU n)⌋₊ + 1

open Filter
open scoped Topology

def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 0 < n →
    (let N : ℝ := 1 + 1 / (n : ℝ)
     2 * N / (N ^ 2 + 1) = foltzX n ∧
     (∀ k : ℕ,
       (foltzC n k < 1 / 2 ↔ foltzX n ^ k < 2 - Real.sqrt 3) ∧
       foltzC n k ≠ 1 / 2 ∧ foltzX n ^ k ≠ 2 - Real.sqrt 3 ∧
       2 * (2 * N / (N ^ 2 + 1)) ^ k / (1 + (2 * N / (N ^ 2 + 1)) ^ (2 * k)) = foltzC n k) ∧
     foltzFirst n (foltzExact n) ∧
     foltzExact n = ⌈foltzL / Real.log (1 + 1 / foltzU n)⌉₊)) ∧
  Tendsto (fun n : ℕ => (foltzExact n : ℝ) / (2 * foltzL * (n : ℝ) ^ 2)) atTop (𝓝 1)
