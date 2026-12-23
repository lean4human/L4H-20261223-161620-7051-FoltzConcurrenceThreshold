import Mathlib
import Target

private theorem foltzU_pos {n : ℕ} (hn : 0 < n) : 0 < foltzU n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold foltzU
  positivity

private theorem foltzL_pos : 0 < foltzL := by
  apply Real.log_pos
  linarith [Real.sqrt_nonneg (3 : ℝ)]

private theorem foltz_log_pos {n : ℕ} (hn : 0 < n) :
    0 < Real.log (1 + 1 / foltzU n) := by
  apply Real.log_pos
  have hu := foltzU_pos hn
  linarith [one_div_pos.mpr hu]

private theorem foltz_rational_power_ne (n k : ℕ) :
    foltzX n ^ k ≠ 2 - Real.sqrt 3 := by
  intro he
  let q : ℚ := (2 * (n : ℚ) * (n + 1)) / (2 * (n : ℚ) * (n + 1) + 1)
  have hq : (q : ℝ) = foltzX n := by
    simp [q, foltzX, foltzU]
  have hi : Irrational (Real.sqrt (3 : ℝ)) := by
    exact_mod_cast Nat.prime_three.irrational_sqrt
  apply hi
  refine ⟨2 - q ^ k, ?_⟩
  push_cast
  rw [hq, he]
  ring

private theorem foltz_threshold {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (foltzC n k < 1 / 2 ↔ foltzX n ^ k < 2 - Real.sqrt 3) ∧
    foltzC n k ≠ 1 / 2 ∧ foltzX n ^ k ≠ 2 - Real.sqrt 3 := by
  have hu := foltzU_pos hn
  have hx : 0 < foltzX n := by unfold foltzX; positivity
  have hx₁ : foltzX n ≤ 1 := by
    unfold foltzX
    apply (div_le_one (by positivity)).mpr
    linarith
  let y := foltzX n ^ k
  have hy : y ≤ 1 := pow_le_one₀ hx.le hx₁
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  -- The larger quadratic root lies above the whole range of y.
  have hfactor : y ^ 2 - 4 * y + 1 =
      (2 - Real.sqrt 3 - y) * (2 + Real.sqrt 3 - y) := by
    linear_combination hs
  have hplus : 0 < 2 + Real.sqrt 3 - y := by
    linarith [Real.sqrt_nonneg (3 : ℝ)]
  have hden : 0 < 1 + y ^ 2 := by positivity
  have hc : foltzC n k = 2 * y / (1 + y ^ 2) := by
    simp [foltzC, y, pow_mul, mul_comm 2 k]
  have hne := foltz_rational_power_ne n k
  refine ⟨?_, ?_, hne⟩
  · rw [hc, div_lt_iff₀ hden]
    calc
      2 * y < 1 / 2 * (1 + y ^ 2) ↔ 0 < y ^ 2 - 4 * y + 1 := by constructor <;> intro h <;> linarith
      _ ↔ y < 2 - Real.sqrt 3 := by
        rw [hfactor, mul_pos_iff_of_pos_right hplus, sub_pos]
  · intro h
    apply hne
    rw [hc] at h
    have he := (div_eq_iff (ne_of_gt hden)).mp h
    have hz : y ^ 2 - 4 * y + 1 = 0 := by linarith
    rw [hfactor, mul_eq_zero] at hz
    exact (sub_eq_zero.mp (hz.resolve_right (ne_of_gt hplus))).symm

private theorem foltz_log_bridge {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (foltzX n ^ k < 2 - Real.sqrt 3 ↔
      foltzL / Real.log (1 + 1 / foltzU n) < (k : ℝ)) ∧
    foltzL / Real.log (1 + 1 / foltzU n) ≠ (k : ℝ) := by
  have hu := foltzU_pos hn
  have hd := foltz_log_pos hn
  have hx : 0 < foltzX n := by unfold foltzX; positivity
  have hbase : foltzX n = (1 + 1 / foltzU n)⁻¹ := by
    unfold foltzX
    have hu₁ : foltzU n + 1 ≠ 0 := by positivity
    have he : 1 + 1 / foltzU n = (foltzU n + 1) / foltzU n := by
      field_simp
    rw [he, inv_div]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hr₁ : 0 < 2 + Real.sqrt (3 : ℝ) := by positivity
  have hr : 2 - Real.sqrt (3 : ℝ) = (2 + Real.sqrt 3)⁻¹ := by
    rw [← one_div, eq_div_iff hr₁.ne']
    linear_combination -hs
  have hr₀ : 0 < 2 - Real.sqrt (3 : ℝ) := by rw [hr]; positivity
  have hp : Real.log (foltzX n ^ k) =
      -(k : ℝ) * Real.log (1 + 1 / foltzU n) := by
    rw [Real.log_pow, hbase, Real.log_inv]
    ring
  have hrlog : Real.log (2 - Real.sqrt (3 : ℝ)) = -foltzL := by
    rw [hr, Real.log_inv, foltzL]
  refine ⟨?_, ?_⟩
  · rw [← Real.log_lt_log_iff (pow_pos hx k) hr₀, hp, hrlog, div_lt_iff₀ hd]
    constructor <;> intro h <;> linarith
  · intro h
    apply foltz_rational_power_ne n k
    apply Real.strictMonoOn_log.injOn
      (show foltzX n ^ k ∈ Set.Ioi 0 from pow_pos hx k) (show _ ∈ Set.Ioi 0 from hr₀)
    rw [hp, hrlog]
    have he := (div_eq_iff hd.ne').mp h
    linarith

private theorem foltz_exact_bounds {n : ℕ} (hn : 0 < n) :
    foltzL * foltzU n ≤ (foltzExact n : ℝ) ∧
    (foltzExact n : ℝ) ≤ foltzL * (foltzU n + 1) + 1 := by
  have hu := foltzU_pos hn
  have hl := foltzL_pos
  let u := foltzU n
  let d := Real.log (1 + 1 / u)
  have hd : 0 < d := foltz_log_pos hn
  have hv : 0 < 1 + 1 / u := by change 0 < 1 + 1 / foltzU n; positivity
  -- The elementary logarithm bounds squeeze its reciprocal between u and u + 1.
  have hlo : 1 / (u + 1) ≤ d := by
    have he : 1 - (1 + 1 / u)⁻¹ = 1 / (u + 1) := by
      have hu₁ : u + 1 ≠ 0 := by dsimp [u]; positivity
      have hrewrite : 1 + 1 / u = (u + 1) / u := by field_simp [show u ≠ 0 from hu.ne']
      rw [hrewrite, inv_div]
      field_simp
      ring
    simpa only [he] using Real.one_sub_inv_le_log_of_pos hv
  have hhi : d ≤ 1 / u := by
    simpa [d] using Real.log_le_sub_one_of_pos hv
  have h₁ : u * d ≤ 1 := by
    simpa [mul_comm] using (le_div_iff₀ hu).mp hhi
  have h₂ : 1 ≤ (u + 1) * d := by
    have hu₁ : 0 < u + 1 := by dsimp [u]; positivity
    simpa [mul_comm] using (div_le_iff₀ hu₁).mp hlo
  have hlower : foltzL * u ≤ foltzL / d := by
    apply (le_div_iff₀ hd).mpr
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h₁ hl.le
  have hupper : foltzL / d ≤ foltzL * (u + 1) := by
    apply (div_le_iff₀ hd).mpr
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h₂ hl.le
  have hfloor := Nat.floor_le (div_nonneg hl.le hd.le)
  have hsucc := Nat.lt_floor_add_one (foltzL / d)
  change foltzL * u ≤ ((⌊foltzL / d⌋₊ + 1 : ℕ) : ℝ) ∧
    ((⌊foltzL / d⌋₊ + 1 : ℕ) : ℝ) ≤ foltzL * (u + 1) + 1
  push_cast
  exact ⟨hlower.trans hsucc.le, add_le_add_left (hfloor.trans hupper) 1⟩

private theorem foltz_growth :
    Filter.Tendsto (fun n : ℕ => (foltzExact n : ℝ) / (2 * foltzL * (n : ℝ) ^ 2))
      Filter.atTop (nhds 1) := by
  have hl := foltzL_pos
  have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto
      (fun n : ℕ => 1 + (n : ℝ)⁻¹ + ((foltzL + 1) / (2 * foltzL)) * ((n : ℝ)⁻¹) ^ 2)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.add hinv).add ((hinv.pow 2).const_mul ((foltzL + 1) / (2 * foltzL)))
  apply tendsto_const_nhds.squeeze' hlim
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hden : 0 < 2 * foltzL * (n : ℝ) ^ 2 := by positivity
    apply (le_div_iff₀ hden).mpr
    have h := (foltz_exact_bounds hn).1
    unfold foltzU at h
    nlinarith [mul_pos hl hn']
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hden : 0 < 2 * foltzL * (n : ℝ) ^ 2 := by positivity
    calc
      (foltzExact n : ℝ) / (2 * foltzL * (n : ℝ) ^ 2) ≤
          (foltzL * (foltzU n + 1) + 1) / (2 * foltzL * (n : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (foltz_exact_bounds hn).2 hden.le
      _ = 1 + (n : ℝ)⁻¹ + ((foltzL + 1) / (2 * foltzL)) * ((n : ℝ)⁻¹) ^ 2 := by
        unfold foltzU
        field_simp
        ring

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, foltz_growth⟩
  intro n hn
  dsimp only
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hamplitude : 2 * (1 + 1 / (n : ℝ)) / ((1 + 1 / (n : ℝ)) ^ 2 + 1) = foltzX n := by
    unfold foltzX foltzU
    have h₁ : (1 + 1 / (n : ℝ)) ^ 2 + 1 ≠ 0 := by positivity
    have h₂ : 2 * (n : ℝ) * (n + 1) + 1 ≠ 0 := by positivity
    field_simp
    ring
  let r := foltzL / Real.log (1 + 1 / foltzU n)
  have hr : 0 ≤ r := div_nonneg foltzL_pos.le (foltz_log_pos hn).le
  have hcross (k : ℕ) : foltzC n k < 1 / 2 ↔ r < (k : ℝ) :=
    (foltz_threshold hn k).1.trans (foltz_log_bridge hn k).1
  refine ⟨hamplitude, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨hiff, hne, hpow⟩ := foltz_threshold hn k
    exact ⟨hiff, hne, hpow, by rw [hamplitude]; rfl⟩
  · constructor
    · exact (hcross _).mpr (by simpa [foltzExact, r] using Nat.lt_floor_add_one r)
    · intro k hk
      exact Nat.succ_le_of_lt ((Nat.floor_lt hr).mpr ((hcross k).mp hk))
  · change ⌊r⌋₊ + 1 = ⌈r⌉₊
    refine le_antisymm ?_ (Nat.ceil_le_floor_add_one r)
    apply Nat.add_one_le_ceil_iff.mpr
    exact lt_of_le_of_ne (Nat.floor_le hr) (Ne.symm (foltz_log_bridge hn ⌊r⌋₊).2)
