import Proofs.nondegenerate_polynomial
set_option autoImplicit false

namespace derivation_frame_existence.spectral_sl2_analytic.valuation_integrality_spectral
open scoped InnerProductSpace
variable {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem c_smul_formula {X Y : Module.End ℂ S} (h : ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, Y v⟫_ℂ) (u : S) : (⟪u, Y (X u)⟫_ℂ).re = ‖X u‖ ^ 2 := by
  rw [← h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _
theorem low (u : S) {w : S} {c : ℝ} (h : ‖w‖ ≤ c) : -(‖u‖ * c) ≤ (⟪u, w⟫_ℂ).re :=
  neg_le_of_abs_le (((Complex.abs_re_le_norm _).trans (norm_inner_le_norm u w)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg u)))
theorem root_of_mapped_polynomial {x C Y N : ℝ} (c : 0 ≤ C) (y : 0 ≤ Y) (n : 0 ≤ N) (h : x ^ 2 ≤ C * Y + C * N ^ 2) : x ≤ √C * (√Y + N) :=
  (abs_le_of_sq_le_sq' (by rw [mul_pow, Real.sq_sqrt c, add_sq, Real.sq_sqrt y]; nlinarith [mul_nonneg c (mul_nonneg (Real.sqrt_nonneg Y) n)])
    (by positivity)).2
theorem le_of_le_default {X y N a b K : ℝ} (n : 0 ≤ N) (p : 0 ≤ a) (q : 0 ≤ b) (k : 0 ≤ K) (h : X + y ^ 2 - N * (K * (y + N)) ≤ b ^ 2 + a ^ 2) :
    2 * X + y ^ 2 ≤ ((K + 2) * (N + a + b)) ^ 2 := by
  have u : N ^ 2 + a ^ 2 + b ^ 2 ≤ (N + a + b) ^ 2 := by nlinarith [mul_nonneg n p, mul_nonneg n q, mul_nonneg p q]
  have v := mul_le_mul_of_nonneg_left u (sq_nonneg (K + 2))
  rw [mul_pow]
  nlinarith [sq_nonneg (y - K * N), sq_nonneg (K * a), sq_nonneg (K * b), mul_nonneg k (sq_nonneg N), mul_nonneg k (sq_nonneg a),
    mul_nonneg k (sq_nonneg b), sq_nonneg N, sq_nonneg a, sq_nonneg b]
theorem index_type_constructor {D D' : Module.End ℂ S} {p p' f f' : ι → Module.End ℂ S} {r r' : ι → ι → Module.End ℂ S} (d : ∀ u v, ⟪D u, v⟫_ℂ = ⟪u, D' v⟫_ℂ)
    (d' : ∀ u v, ⟪D' u, v⟫_ℂ = ⟪u, D v⟫_ℂ) (hp : ∀ i u v, ⟪p i u, v⟫_ℂ = ⟪u, p' i v⟫_ℂ) (hf : ∀ i u v, ⟪f i u, v⟫_ℂ = ⟪u, f' i v⟫_ℂ)
    (e : D * D' + D' * D = ∑ i, p' i * p i + ∑ i, f' i * f i + ∑ i, ∑ j, (r i j + r' i j))
    (hr : ∀ i j, ∃ C ≥ (0 : ℝ), ∀ u, ‖r i j u‖ ≤ C * (√(∑ i, ‖f i u‖ ^ 2) + ‖u‖) ∧ ‖r' i j u‖ ≤ C * (√(∑ i, ‖f i u‖ ^ 2) + ‖u‖)) :
    ∃ K : ℝ, ∀ u, √(∑ i, ‖f i u‖ ^ 2) ≤ K * (‖u‖ + ‖D u‖ + ‖D' u‖) ∧ ∀ i, ‖p i u‖ ≤ K * (‖u‖ + ‖D u‖ + ‖D' u‖) := by
  choose C c0 hC using hr
  have k : 0 ≤ ∑ i, ∑ j, (C i j + C i j) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => add_nonneg (c0 i j) (c0 i j)
  refine ⟨∑ i, ∑ j, (C i j + C i j) + 2, fun u => ?_⟩
  have a := low u (w := (∑ i, ∑ j, (r i j + r' i j)) u) (c := (∑ i, ∑ j, (C i j + C i j)) * (√(∑ i, ‖f i u‖ ^ 2) + ‖u‖)) (by
    simp only [LinearMap.sum_apply, Finset.sum_mul]
    exact norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => (norm_add_le_of_le (hC i j u).1 (hC i j u).2).trans_eq (add_mul _ _ _).symm)
  have b := congrArg (fun X : Module.End ℂ S => (⟪u, X u⟫_ℂ).re) e
  generalize ∑ i, ∑ j, (r i j + r' i j) = R at a b
  simp only [LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, inner_add_right, inner_sum, Complex.add_re, Complex.re_sum, c_smul_formula d, c_smul_formula d',
    c_smul_formula (hp _), c_smul_formula (hf _)] at b
  have y : 0 ≤ ∑ i, ‖f i u‖ ^ 2 := by positivity
  have x : 0 ≤ ∑ i, ‖p i u‖ ^ 2 := by positivity
  have c := le_of_le_default (X := ∑ i, ‖p i u‖ ^ 2) (y := √(∑ i, ‖f i u‖ ^ 2)) (norm_nonneg u) (norm_nonneg (D u)) (norm_nonneg (D' u)) k
    (by rw [Real.sq_sqrt y]; linarith)
  exact ⟨(abs_le_of_sq_le_sq' (by linarith) (by positivity)).2, fun i => (abs_le_of_sq_le_sq' (by
    linarith [Finset.single_le_sum (f := fun i => ‖p i u‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i), sq_nonneg √(∑ i, ‖f i u‖ ^ 2)])
    (by positivity)).2⟩
theorem degree_2 {n d : ℕ} {F : MvPolynomial (Fin n) ℂ} (h : F.IsHomogeneous d) (i j : Fin n) :
    (MvPolynomial.pderiv i (MvPolynomial.pderiv j F)).totalDegree ≤ d - 1 := h.pderiv.pderiv.totalDegree_le.trans (Nat.sub_le _ _)

end derivation_frame_existence.spectral_sl2_analytic.valuation_integrality_spectral

namespace derivation_frame_existence.spectral_sl2_analytic
open MvPolynomial

theorem opaque_five_hypothesis_implication : entropy_admissibility → all_models_satisfy_leibniz_rule → kahler_pair_anticommutation_holds_for_all_models → weighted_bound_with_powers → polynomial_norm_transfer_inequality → boundedness_implies_weighted_bound_for_all_models := by
  intro la full_witness_property bounding_sequence power_sum_product_bound dom n S _ _ M d F d2 hF
  have L : M.operator_relations := la n S M
  have g : ∀ g : hermitian_complex_structure n, g.totalDegree ≤ d - 1 → ∃ C ≥ (0 : ℝ), ∀ u, ‖M.m g u‖ ≤ C * (√(∑ i, ‖M.m (pderiv i F) u‖ ^ 2) + ‖u‖) := fun g l => by
    obtain ⟨C, c0, h⟩ := power_sum_product_bound n d F g d2 hF l
    exact ⟨√C, Real.sqrt_nonneg C, fun u => valuation_integrality_spectral.root_of_mapped_polynomial c0 (by positivity) (norm_nonneg u) (dom n S M g (fun i => pderiv i F) C C h u)⟩
  obtain ⟨K, hK⟩ := valuation_integrality_spectral.index_type_constructor (D := M.D F) (D' := M.D' F) (p := M.p) (p' := M.p') (f := fun i => M.m (pderiv i F)) (f' := fun i => M.m' (pderiv i F))
    (r := fun i j => M.e (.inl i) * M.e' (.inr j) * M.m (pderiv i (pderiv j F)))
    (r' := fun i j => M.e (.inr i) * M.e' (.inl j) * M.m' (pderiv i (pderiv j F)))
    (bounding_sequence n S M F).adj (bounding_sequence n S M F).adj.symm L.weight_split_3 (fun i => M.ring_hom_preserves_adjoin_membership (pderiv i F)) (full_witness_property n S M F _ rfl).1 fun i j => by
      obtain ⟨C, c0, h⟩ := g _ (valuation_integrality_spectral.degree_2 hF.1 i j)
      refine ⟨C, c0, fun u => ?_⟩
      simp only [Module.End.mul_apply]
      exact ⟨(L.enorm _ _).1.trans ((L.enorm _ _).2.trans (h u)), (L.enorm _ _).1.trans ((L.enorm _ _).2.trans ((L.max_normalized_valuation_ratio _ u).trans_le (h u)))⟩
  refine ⟨fun q l => ?_, fun i => ⟨K, fun u => (hK u).2 i⟩⟩
  obtain ⟨C, c0, h⟩ := g q l
  refine ⟨C * (K + 1), fun u => (h u).trans ?_⟩
  rw [mul_assoc, inv_fun_decode, add_one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hK u).1 ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _)))) c0

end derivation_frame_existence.spectral_sl2_analytic
