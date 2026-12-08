-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.ConceptDynamics.GraphColoring.JacoMaximumSet

open D5.S0.Certificates.JacoExponentialDominationRefutation (endpointTable jacoRight Adj)
open D5.S3.ConceptDynamics.GraphColoring.JacoDomPathDiameterRefutation (jaco)
open D5.S3.ConceptDynamics.GraphColoring.JacoAdditionLaw (frac)
open D5.S3.ConceptDynamics.GraphColoring.JacoMaximumSet (jaconian)

private theorem kok_golden_inverse :
    Real.goldenRatio⁻¹ + (Real.goldenRatio ^ 2)⁻¹ = 1 := by
  rw [← inv_pow, Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]
  ring

private theorem kok_golden_square_bound : (5 : ℝ) / 2 < Real.goldenRatio ^ 2 := by
  rw [Real.goldenRatio_sq, Real.goldenRatio]
  have hs : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 5
  nlinarith [sq_nonneg (Real.sqrt 5 - 2)]

private theorem kok_endpoint_table_eq (n : ℕ) : kokEndpointTable n = endpointTable n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [kokEndpointTable, endpointTable, ih]; rfl

private theorem kok_graph_eq (n : ℕ) : kokJaco n = jaco n := by
  have endpoint (i : ℕ) : kokRightEndpoint i = jacoRight i := by
    unfold kokRightEndpoint jacoRight
    rw [kok_endpoint_table_eq]
  ext v w
  simp only [kokJaco, jaco, Adj, endpoint]

private theorem kok_filter_max_congr {n : ℕ} (G H : SimpleGraph (KokJacoVertex n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) :
    (Finset.univ.filter fun v => G.degree v = G.maxDegree) =
      (Finset.univ.filter fun v => H.degree v = H.maxDegree) := by
  subst H
  rename_i decG decH
  have hdec : decG = decH := Subsingleton.elim _ _
  cases hdec
  rfl

private theorem kok_singleton_criterion (n : ℕ) (hn : 3 ≤ n) :
    (kokMaximumVertices n).card = 1 ↔ frac n < 1 - Real.goldenRatio⁻¹ := by
  have upstream := D5.S3.ConceptDynamics.GraphColoring.JacoMaximumSet.result
  have hset : kokMaximumVertices n = jaconian n := by
    unfold kokMaximumVertices jaconian
    rw [kok_filter_max_congr _ _ (kok_graph_eq n)]
  rw [hset]
  have hcard := (upstream.2.1 n (by omega)).2.2.1
  have ha : 0 < Real.goldenRatio ^ 2 := by positivity
  have hpos : 0 ≤ frac n := Int.fract_nonneg _
  have hprod := mul_nonneg hpos ha.le
  have hinv : Real.goldenRatio ^ 2 * (Real.goldenRatio ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ ha.ne'
  have hthreshold : 1 - Real.goldenRatio⁻¹ = (Real.goldenRatio ^ 2)⁻¹ := by
    linarith [kok_golden_inverse]
  rw [hthreshold, ← mul_lt_mul_iff_right₀ ha, hinv, mul_comm (Real.goldenRatio ^ 2)]
  constructor
  · intro hx
    have hf : ⌊frac n * Real.goldenRatio ^ 2⌋ = 0 := by omega
    simpa only [Int.cast_zero, zero_add] using (Int.floor_eq_iff.mp hf).2
  · intro hx
    have hf : ⌊frac n * Real.goldenRatio ^ 2⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa only [Int.cast_zero] using hprod, by simpa using hx⟩
    omega

private theorem kok_shifted_range (n : ℕ) (hn : 3 ≤ n) :
    frac n < 1 - Real.goldenRatio⁻¹ ↔
      ∃ t : ℕ, 1 ≤ t ∧ (n : ℤ) = kokShiftedUpperWythoff t := by
  let alpha : ℝ := Real.goldenRatio ^ 2
  let m : ℤ := (n : ℤ) + 2
  let y : ℝ := (m : ℝ) / Real.goldenRatio
  let k : ℤ := m - ⌊y⌋
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have ha1 : 1 < alpha := by
    dsimp [alpha]
    linarith [kok_golden_square_bound]
  have hm : (5 : ℝ) ≤ (m : ℝ) := by dsimp [m]; exact_mod_cast (show (5 : ℤ) ≤ (n : ℤ) + 2 by omega)
  have hy : y = (m : ℝ) * (1 - alpha⁻¹) := by
    dsimp [y]
    rw [div_eq_mul_inv]
    congr 1
    change Real.goldenRatio⁻¹ = 1 - (Real.goldenRatio ^ 2)⁻¹
    linarith [kok_golden_inverse]
  have hx : frac n = y - (⌊y⌋ : ℝ) := by
    simp only [frac, Int.fract, y, m, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
  have hpos : 0 ≤ frac n := Int.fract_nonneg _
  have hlt : frac n < 1 := Int.fract_lt_one _
  have hscale : (k : ℝ) * alpha = (m : ℝ) + frac n * alpha := by
    have hinv : alpha⁻¹ * alpha = 1 := inv_mul_cancel₀ ha.ne'
    simp only [k, Int.cast_sub]
    rw [hx, hy]
    linear_combination (m : ℝ) * hinv
  have hcrit : frac n < 1 - Real.goldenRatio⁻¹ ↔ frac n * alpha < 1 := by
    have hinv : alpha⁻¹ * alpha = 1 := inv_mul_cancel₀ ha.ne'
    rw [show 1 - Real.goldenRatio⁻¹ = alpha⁻¹ by
      change 1 - Real.goldenRatio⁻¹ = (Real.goldenRatio ^ 2)⁻¹
      linarith [kok_golden_inverse]]
    rw [← mul_lt_mul_iff_right₀ ha, mul_comm alpha, mul_comm alpha, hinv]
  constructor
  · intro h
    have hproduct := hcrit.mp h
    have ha3 : alpha < 3 := by
      dsimp [alpha]
      rw [Real.goldenRatio_sq, Real.goldenRatio]
      have hs : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 5]
    have hk : 2 ≤ k := by
      by_contra hnot
      have hkle : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
      nlinarith [mul_nonneg hpos ha.le, mul_le_mul_of_nonneg_right hkle ha.le]
    let t : ℕ := (k - 1).toNat
    have ht : (t : ℤ) + 1 = k := by
      dsimp [t]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have htR : (t : ℝ) + 1 = (k : ℝ) := by exact_mod_cast ht
    have hf : ⌊((t : ℝ) + 1) * alpha⌋ = m := by
      rw [htR, Int.floor_eq_iff, hscale]
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg hpos ha.le)
      · linarith
    refine ⟨t, by omega, ?_⟩
    change (n : ℤ) = ⌊((t : ℝ) + 1) * alpha⌋ - 2
    rw [hf]
    simp [m]
  · rintro ⟨t, _, ht⟩
    have hf : ⌊((t : ℝ) + 1) * alpha⌋ = m := by
      change (n : ℤ) = ⌊((t : ℝ) + 1) * alpha⌋ - 2 at ht
      dsimp [m]
      omega
    obtain ⟨hlo, hhi⟩ := Int.floor_eq_iff.mp hf
    have hklo : (m : ℝ) ≤ (k : ℝ) * alpha := by
      rw [hscale]
      exact le_add_of_nonneg_right (mul_nonneg hpos ha.le)
    have hkhi : (k : ℝ) * alpha < (m : ℝ) + alpha := by
      rw [hscale]
      linarith [mul_lt_mul_of_pos_right hlt ha]
    have hk : k = (t : ℤ) + 1 := by
      rcases lt_trichotomy k ((t : ℤ) + 1) with h | h | h
      · have hle : (k : ℝ) + 1 ≤ (t : ℝ) + 1 := by
          exact_mod_cast (show k + 1 ≤ (t : ℤ) + 1 by omega)
        nlinarith [mul_le_mul_of_nonneg_right hle ha.le]
      · exact h
      · have hle : (t : ℝ) + 1 + 1 ≤ (k : ℝ) := by
          exact_mod_cast (show (t : ℤ) + 1 + 1 ≤ k by omega)
        nlinarith [mul_le_mul_of_nonneg_right hle ha.le]
    have hkR : (k : ℝ) = (t : ℝ) + 1 := by exact_mod_cast hk
    apply hcrit.mpr
    linarith [show (k : ℝ) * alpha = ((t : ℝ) + 1) * alpha by rw [hkR]]

theorem wishpool_solution : wishpool_target_prop := by
  have classify (n : ℕ) (hn : 3 ≤ n) :=
    (kok_singleton_criterion n hn).trans (kok_shifted_range n hn)
  refine ⟨classify, fun t => (kokShiftedUpperWythoff t).toNat, ?_⟩
  intro t ht
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hlo : (3 : ℤ) ≤ kokShiftedUpperWythoff t := by
    unfold kokShiftedUpperWythoff
    have hfloor : (5 : ℤ) ≤ ⌊((t : ℝ) + 1) * Real.goldenRatio ^ 2⌋ := by
      rw [Int.le_floor]
      push_cast
      nlinarith [kok_golden_square_bound,
        mul_nonneg (sub_nonneg.mpr htR) (sq_nonneg Real.goldenRatio)]
    omega
  have hcast := Int.toNat_of_nonneg (show 0 ≤ kokShiftedUpperWythoff t by omega)
  have hn : 3 ≤ (kokShiftedUpperWythoff t).toNat := by omega
  exact ⟨hn, hcast, (classify _ hn).mpr ⟨t, ht, hcast⟩⟩
