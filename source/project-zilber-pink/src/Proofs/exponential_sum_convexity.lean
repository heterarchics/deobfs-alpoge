import Mathlib

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core.auto_prop
open Finset Module
open scoped InnerProductSpace

section
variable {ι : Type} [Fintype ι] {c l : ι → ℝ}
def real_to_complex (c l : ι → ℝ) (t : ℝ) : ℝ := ∑ i, Real.exp (t * l i) * c i
theorem height_one_real (c0 : ∀ i, 0 ≤ c i) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (h : real_to_complex c l 1 ≤ real_to_complex c l 0) : real_to_complex c l t ≤ real_to_complex c l 0 := by
  have : real_to_complex c l t ≤ (1 - t) * real_to_complex c l 0 + t * real_to_complex c l 1 := by
    simp only [real_to_complex, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := convexOn_exp.2 (Set.mem_univ (0 * l i)) (Set.mem_univ (1 * l i)) (sub_nonneg.2 t1) t0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at this
    rw [show (1 - t) * (0 * l i) + t * (1 * l i) = t * l i by ring] at this
    nlinarith [mul_le_mul_of_nonneg_right this (c0 i)]
  nlinarith [mul_le_mul_of_nonneg_left h t0]
theorem l_fixes_phi_v_u (c0 : ∀ i, 0 ≤ c i) {K : ℝ} (h : ∀ n : ℕ, real_to_complex c l n ≤ K) {i : ι} (z : c i ≠ 0) : l i ≤ 0 := by
  by_contra! p
  have q := mul_pos p ((c0 i).lt_of_ne' z)
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (l i * c i))
  have a := (single_le_sum (f := fun i => Real.exp (n * l i) * c i) (fun j _ => mul_nonneg (Real.exp_pos _).le (c0 j))
    (mem_univ i)).trans (h n)
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (n * l i)) (c0 i), (div_lt_iff₀ q).1 hn, c0 i]
theorem minimum_exponential_sum_implies_zero_derivative (h : ∀ t, real_to_complex c l 0 ≤ real_to_complex c l t) : ∑ i, l i * c i = 0 := by
  have : HasDerivAt (real_to_complex c l) _ 0 := HasDerivAt.fun_sum fun i _ => (((hasDerivAt_id' (0 : ℝ)).mul_const (l i)).exp).mul_const (c i)
  simpa using IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall h) this
end

theorem annihilator_is_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] {S : Set F} (c : IsClosed S)
    (s : ∀ p ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • p ∈ S) (r : ∀ u, (∀ n : ℕ, (n : ℝ) • u ∈ S) → u = 0) : IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded c (by_contra fun b => ?_)
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ => Metric.sphere (0 : F) 1 ∩ (fun u => (n : ℝ) • u) ⁻¹' S) (fun n u m => ⟨m.1, by
      have p : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have := s _ m.2 (n / (n + 1 : ℕ)) (by positivity) ((div_le_one p).2 (by simp))
      rwa [smul_smul, div_mul_cancel₀ _ p.ne'] at this⟩) (fun n => by
      obtain ⟨p, m, q⟩ : ∃ p ∈ S, n < ‖p‖ := by
        by_contra! k
        exact b (isBounded_iff_forall_norm_le.2 ⟨n, k⟩)
      have z := n.cast_nonneg.trans_lt q
      refine ⟨‖p‖⁻¹ • p, by simp [norm_smul, z.ne'], ?_⟩
      have := s _ m (n / ‖p‖) (by positivity) ((div_le_one z).2 q.le)
      rwa [div_eq_mul_inv, ← smul_smul] at this)
    ((isCompact_sphere 0 1).inter_right (c.preimage (continuous_const_smul _)))
    fun n => Metric.isClosed_sphere.inter (c.preimage (continuous_const_smul _))
  rw [Set.mem_iInter] at hu
  have := (hu 0).1
  rw [r u fun n => (hu n).2] at this
  simp at this

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem exponential_map_on_endomorphisms : ∃ X : End ℂ E → End ℂ E, (∀ p v (μ : ℂ), p v = μ • v → X p v = Complex.exp μ • v) ∧
    (∀ p q, p * q = q * p → X (p + q) = X p * X q) ∧ ∀ (B : E →ₗ[ℂ] End ℂ E) v, Continuous fun h => X (B h) v := by
  have := FiniteDimensional.complete ℂ E
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  refine ⟨fun p => (NormedSpace.exp (LinearMap.toContinuousLinearMap p) : E →L[ℂ] E), fun p v μ h => ?_, fun p q h => ?_, fun B v => ?_⟩
  · have k : ∀ n : ℕ, (LinearMap.toContinuousLinearMap p ^ n) v = μ ^ n • v := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, pow_succ, mul_smul, ← h]; rfl
    have a := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (LinearMap.toContinuousLinearMap p)).mapL (ContinuousLinearMap.apply ℂ E v)
    have b := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) μ).smul_const v
    simp only [NormedSpace.expSeries_apply_eq, ContinuousLinearMap.apply_apply, _root_.smul_apply, k] at a
    simp only [NormedSpace.expSeries_apply_eq, smul_assoc] at b
    rw [Complex.exp_eq_exp_ℂ]
    exact a.unique b
  · have : Commute (LinearMap.toContinuousLinearMap p) (LinearMap.toContinuousLinearMap q) :=
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v
    simp only [map_add]
    rw [NormedSpace.exp_add_of_commute this]
    rfl
  · exact (ContinuousLinearMap.apply ℂ E v).continuous.comp (NormedSpace.exp_continuous.comp
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B).continuous_of_finiteDimensional)

abbrev with_gamma_bound (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := OrthonormalBasis (Fin (finrank ℂ E)) ℂ E
def multiplicative_submultiplicative (T : End ℂ E) (b : with_gamma_bound E) (l : Fin (finrank ℂ E) → ℝ) : Prop := ∀ i, T (b i) = (l i : ℂ) • b i
variable {T T' : End ℂ E} {b : with_gamma_bound E} {l l' : Fin (finrank ℂ E) → ℝ}
theorem opaque_main_conclusion (h : T.IsSymmetric) : ∃ b l, multiplicative_submultiplicative T b l := ⟨_, _, h.apply_eigenvectorBasis rfl⟩
omit [FiniteDimensional ℂ E]
theorem multiplicative_submultiplicative.ad_scaling_real_extended (h : multiplicative_submultiplicative T b l) (i) (v : E) : ⟪b i, T v⟫_ℂ = l i * ⟪b i, v⟫_ℂ :=
  LinearMap.congr_fun (show innerₛₗ ℂ (b i) ∘ₗ T = (l i : ℂ) • innerₛₗ ℂ (b i) from b.toBasis.ext fun j => by
    show ⟪b i, T (b j)⟫_ℂ = l i * ⟪b i, b j⟫_ℂ
    rw [h j, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal i j]
    split_ifs with e <;> simp [*]) v
theorem multiplicative_submultiplicative.sym (h : multiplicative_submultiplicative T b l) : T.IsSymmetric := fun u v => by
  rw [← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner u]
  refine sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (T u), h.ad_scaling_real_extended, h.ad_scaling_real_extended, map_mul, inner_conj_symm, Complex.conj_ofReal]
  ring
theorem multiplicative_submultiplicative.product_upper_set (h : multiplicative_submultiplicative T b l) (v : E) : (⟪v, T v⟫_ℂ).re = ∑ i, l i * ‖⟪b i, v⟫_ℂ‖ ^ 2 := by
  rw [← b.sum_inner_mul_inner, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [h.ad_scaling_real_extended, ← inner_conj_symm v, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
theorem multiplicative_submultiplicative.transpose_2 (h : multiplicative_submultiplicative T b l) (h' : multiplicative_submultiplicative T' b l') {μ μ' : ℝ} (e : ∀ i, l i = μ → l' i = μ') {v : E} (k : T v = (μ : ℂ) • v) :
    T' v = (μ' : ℂ) • v := by
  refine b.repr.injective (PiLp.ext fun i => ?_)
  have := h.ad_scaling_real_extended i v
  rw [k, inner_smul_right] at this
  rw [b.repr_apply_apply, b.repr_apply_apply, h'.ad_scaling_real_extended, inner_smul_right]
  rcases mul_eq_mul_right_iff.1 this with q | q
  · rw [e i (Complex.ofReal_injective q).symm]
  · rw [q, mul_zero, mul_zero]
theorem multiplicative_submultiplicative.to_nat_primrec (h : multiplicative_submultiplicative T b l) (p : ∀ i, 0 < l i) {v : E} (z : v ≠ 0) : 0 < (⟪v, T v⟫_ℂ).re := by
  obtain ⟨i, k⟩ : ∃ i, ⟪b i, v⟫_ℂ ≠ 0 := by
    by_contra! k
    exact z (by rw [← b.sum_repr' v]; simp [k])
  rw [h.product_upper_set]
  exact sum_pos' (fun j _ => mul_nonneg (p j).le (sq_nonneg _)) ⟨i, mem_univ i, mul_pos (p i) (pow_pos (norm_pos_iff.2 k) 2)⟩
theorem double_bracket_vanishes {J : Type} [Fintype J] {v : J → E} (h : ∑ j, ⟪v j, v j⟫_ℂ = 0) (j : J) : v j = 0 := by
  have := congrArg Complex.re h
  rw [Complex.re_sum] at this
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((inner_self_eq_norm_sq (𝕜 := ℂ) (v j)).symm.trans
    ((sum_eq_zero_iff_of_nonneg fun i _ => inner_self_nonneg (𝕜 := ℂ) (x := v i)).1 this j (mem_univ j))))

theorem transpose_2 [FiniteDimensional ℂ E] {J : Type} [Fintype J] {y : J → End ℂ E} (h : ∑ j, (y j * star (y j) - star (y j) * y j) = 0)
    (W : Submodule ℂ E) (s : ∀ j, ∀ w ∈ W, y j w ∈ W) : ∃ π : End ℂ E, LinearMap.IsProj W π ∧ ∀ j v, π v = 0 → π (y j v) = 0 := by
  obtain ⟨π, p, q⟩ : ∃ π : End ℂ E, LinearMap.IsProj W π ∧ star π = π :=
    ⟨W.starProjection, ⟨W.starProjection_apply_mem, fun _ => Submodule.starProjection_eq_self_iff.2⟩,
      W.starProjection_isSymmetric.adjoint_eq⟩
  have p2 : π * π = π := LinearMap.ext fun v => p.2 _ (p.1 v)
  have two_pow_le_ack_three : ∀ j, π * (y j * π) = y j * π := fun j => LinearMap.ext fun v => p.2 _ (s j _ (p.1 v))
  obtain ⟨z, hz⟩ : ∃ z : J → End ℂ E, ∀ j, z j = π * y j - y j * π := ⟨_, fun _ => rfl⟩
  have t : ∀ j, LinearMap.trace ℂ E (z j * star (z j)) = LinearMap.trace ℂ E (π * (y j * star (y j) - star (y j) * y j) * π) := fun j => by
    have a := congrArg star (two_pow_le_ack_three j)
    simp only [star_mul, q] at a
    have e : z j * star (z j) = π * (y j * star (y j)) * π - y j * π * (π * star (y j)) := by
      rw [hz, star_sub, star_mul, star_mul, q]
      linear_combination (norm := noncomm_ring) 2 • (y j * p2 * star (y j)) - two_pow_le_ack_three j * star (y j) - y j * a
    rw [e, mul_sub, sub_mul, map_sub, map_sub, LinearMap.trace_mul_comm _ (y j * π)]
    simp only [mul_assoc]
  have u : ∑ k : J × Fin (finrank ℂ E), ⟪star (z k.1) (stdOrthonormalBasis ℂ E k.2), star (z k.1) (stdOrthonormalBasis ℂ E k.2)⟫_ℂ = 0 := by
    rw [Fintype.sum_prod_type]
    refine (sum_congr rfl fun j _ => ?_).trans (show ∑ j, LinearMap.trace ℂ E (z j * star (z j)) = 0 by
      simp only [t]; rw [← map_sum, ← sum_mul, ← mul_sum, h, mul_zero, zero_mul, map_zero])
    rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ E)]
    exact sum_congr rfl fun i _ => LinearMap.adjoint_inner_left _ _ _
  refine ⟨π, p, fun j v k => ?_⟩
  have : z j = 0 := star_eq_zero.1 ((stdOrthonormalBasis ℂ E).toBasis.ext fun i => double_bracket_vanishes u (j, i))
  simpa [hz, k] using LinearMap.congr_fun this v

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] (B : E →ₗ[ℂ] End ℂ E) (M V : Submodule ℂ E)
def exists_le_A_k_R (p : End ℂ E) : Submodule ℂ E := .span ℂ {v | ∃ t : ℝ, 0 ≤ t ∧ p v = (t : ℂ) • v}
def centralizing_element (c : E) : Prop := ∀ a ∈ M, B a c = 0
structure braid_structure : Prop where
  alt : ∀ x y, B x y = -B y x
  jac : ∀ x y, B (B x y) = B x * B y - B y * B x
  inj : Function.Injective B
  property_downward : ∀ d : End ℂ E, (∀ x, B (d x) = d * B x - B x * d) → ∃ h, B h = d
  hV : ∀ x ∈ V, ∀ c, centralizing_element B M c → B x c = 0
  key : ∀ h, ⨆ t : ℝ, End.eigenspace (B h) t = ⊤ → V ≤ exists_le_A_k_R (B h) → ∀ a ∈ M, a ∈ exists_le_A_k_R (B h) ∧ (a ∈ exists_le_A_k_R (B (-h)) → B h a = 0)
def main_conjunction_structure : Prop := (∀ c, (∀ x ∈ V, B x c = 0) → centralizing_element B M c) ∧ ∀ W : Submodule ℂ E, (∀ x ∈ V, ∀ w ∈ W, B x w ∈ W) →
  ∃ W', IsCompl W W' ∧ ∀ x ∈ V, ∀ w ∈ W', B x w ∈ W'
def automorphism_preserving_B (g : End ℂ E) : Prop := (∀ x y, g (B x y) = B (g x) (g y)) ∧ ∀ c, centralizing_element B M c → g c = c
def eigenvector_equation (σ : E →ₛₗ[starRingEnd ℂ] E) : Submodule ℝ E where
  carrier := {h | σ h = h ∧ ∀ c, centralizing_element B M c → B h c = 0}
  add_mem' := fun a b => ⟨by rw [map_add, a.1, b.1], fun c k => by rw [map_add, LinearMap.add_apply, a.2 c k, b.2 c k, add_zero]⟩
  zero_mem' := ⟨map_zero σ, fun c _ => by rw [map_zero, LinearMap.zero_apply]⟩
  smul_mem' := fun t h a => by
    rw [← Complex.coe_smul]
    exact ⟨by rw [map_smulₛₗ, a.1, Complex.conj_ofReal], fun c k => by rw [map_smul, LinearMap.smul_apply, a.2 c k, smul_zero]⟩
def main_hypothesis_bundle_derivations_valuations_frobenius : Submodule ℝ E := (⨅ a ∈ M, LinearMap.ker (B a)).restrictScalars ℝ
variable {B M V}
theorem construct_H_from_e {c : E} : c ∈ main_hypothesis_bundle_derivations_valuations_frobenius B M ↔ centralizing_element B M c := by simp [main_hypothesis_bundle_derivations_valuations_frobenius, centralizing_element]
theorem automorphism_preserving_B.mul {g g' : End ℂ E} (h : automorphism_preserving_B B M g) (h' : automorphism_preserving_B B M g') : automorphism_preserving_B B M (g * g') :=
  ⟨fun x y => by simp only [End.mul_apply, h.1, h'.1], fun c k => by rw [End.mul_apply, h'.2 c k, h.2 c k]⟩
theorem braid_structure.swap_flag (s : braid_structure B M V) {x y : E} (h : B x y = 0) : B y x = 0 := by rw [s.alt, h, neg_zero]
theorem braid_structure.mapped_G_satisfies_condition (s : braid_structure B M V) {x y : E} (h : B x y = 0) : B x * B y = B y * B x := by
  rw [← sub_eq_zero, ← s.jac, h, map_zero]
theorem top {ι : Type} [Fintype ι] {T : End ℂ E} {e : ι → E} {l : ι → ℝ} (h : ∀ i, T (e i) = (l i : ℂ) • e i)
    (s : ∀ v, ∃ w : ι → ℂ, ∑ i, w i • e i = v) : ⨆ t : ℝ, T.eigenspace t = ⊤ := eq_top_iff.2 fun v _ => by
  obtain ⟨w, rfl⟩ := s v
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (l i) (End.mem_eigenspace_iff.2 (h i)))
end

variable [FiniteDimensional ℂ E] {B : E →ₗ[ℂ] End ℂ E} {M V : Submodule ℂ E} {σ : E →ₛₗ[starRingEnd ℂ] E} (s : braid_structure B M V)
  (adj : ∀ a, B (σ a) = star (B a))
include adj in
theorem closure_transfer_across_spans {h : E} (e : σ h = h) : ∃ b l, multiplicative_submultiplicative (B h) b l :=
  opaque_main_conclusion ((LinearMap.isSymmetric_iff_isSelfAdjoint _).2 ((adj h).symm.trans (congrArg B e)))
include s adj
theorem at_5 (a : E) : σ (σ a) = a := s.inj (by rw [adj, adj, star_star])
theorem block_extract_lower_right (x y : E) : σ (B x y) = B (σ y) (σ x) := s.inj (by rw [adj, s.jac, s.jac, adj, adj, star_sub, star_mul, star_mul])
theorem weight_function_sieve_bilinear_intersection_axioms {x y : E} (h : B (σ x) y = 0) : B x (σ y) = 0 := by rw [← at_5 s adj x, ← block_extract_lower_right s adj, s.swap_flag h, map_zero]
variable (hM : ∀ a ∈ M, σ a ∈ M)
include hM
theorem matrix_left_inverse {h : E} (e : σ h = h) (k : V ≤ exists_le_A_k_R (B h)) : centralizing_element B M h := fun a m => by
  obtain ⟨b, l, p⟩ := closure_transfer_across_spans adj e
  have K := s.key h (top p fun v => ⟨_, b.sum_repr' v⟩) k
  refine s.swap_flag ((K a m).2 ?_)
  rw [← at_5 s adj a]
  refine Submodule.span_le (p := (exists_le_A_k_R (B (-h))).comap σ) |>.2 ?_ (K _ (hM a m)).1
  rintro v ⟨t, t0, q⟩
  refine Submodule.subset_span ⟨t, t0, ?_⟩
  rw [map_neg, LinearMap.neg_apply, ← s.alt, ← e, ← block_extract_lower_right s adj, q, map_smulₛₗ, Complex.conj_ofReal]

theorem basis_product {J : Type} [Fintype J] (x : J → E) (hx : Submodule.span ℂ (Set.range x) = V) : ∃ g g' : End ℂ E, g' * g = 1 ∧ g * g' = 1 ∧
    automorphism_preserving_B B M g ∧ ∀ q ∈ eigenvector_equation B M σ, ∑ j, (⟪g (x j), B q (g (x j))⟫_ℂ).re = 0 := by
  obtain ⟨X, span_of_bilinear_pair, span_of_pair, normalized_projection_continuity⟩ := exponential_map_on_endomorphisms (E := E)
  have xV : ∀ j, x j ∈ V := fun j => hx ▸ Submodule.subset_span ⟨j, rfl⟩
  have schwarz_form_and_metric_smoothness : X 0 = 1 := LinearMap.ext fun v => by simpa using span_of_bilinear_pair 0 v 0 (by simp)
  have ex : ∀ {h b l} (t : ℝ), multiplicative_submultiplicative (B h) b l → multiplicative_submultiplicative (X (B (t • h))) b fun i => Real.exp (t * l i) := fun t p i => by
    rw [Complex.ofReal_exp]
    exact span_of_bilinear_pair _ _ _ (by rw [← Complex.coe_smul, map_smul, LinearMap.smul_apply, p i, smul_smul, Complex.ofReal_mul])
  have up : ∀ h ∈ eigenvector_equation B M σ, automorphism_preserving_B B M (X (B h)) ∧ (X (B h)).IsSymmetric ∧ ∀ v, v ≠ 0 → 0 < (⟪v, X (B h) v⟫_ℂ).re := fun h m => by
    obtain ⟨b, l, p⟩ := closure_transfer_across_spans adj m.1
    have q := ex 1 p
    rw [one_smul] at q
    refine ⟨⟨LinearMap.congr_fun₂ (show B.compr₂ (X (B h)) = B.compl₁₂ (X (B h)) (X (B h)) from
      LinearMap.ext_basis b.toBasis b.toBasis fun i j => ?_), fun c k => by simpa using span_of_bilinear_pair _ c 0 (by rw [m.2 c k, zero_smul])⟩,
      q.sym, fun v => q.to_nat_primrec fun _ => Real.exp_pos _⟩
    show X (B h) (B (b i) (b j)) = B (X (B h) (b i)) (X (B h) (b j))
    have := LinearMap.congr_fun (s.jac h (b i)) (b j)
    simp only [LinearMap.sub_apply, End.mul_apply, p i, p j, map_smul, LinearMap.smul_apply] at this
    rw [span_of_bilinear_pair _ _ (l j + l i) (by rw [add_smul, this, add_sub_cancel]), span_of_bilinear_pair _ _ _ (p i), span_of_bilinear_pair _ _ _ (p j), map_smul, map_smul,
      LinearMap.smul_apply, smul_smul, Complex.exp_add]
  have bounded_of_succ : ∀ g, automorphism_preserving_B B M g → g.IsSymmetric → (∀ v, v ≠ 0 → 0 < (⟪v, g v⟫_ℂ).re) → ∃ h ∈ eigenvector_equation B M σ, X (B h) = g := fun g G y z => by
    obtain ⟨b, ν, p⟩ := opaque_main_conclusion y
    have n0 : ∀ i, 0 < ν i := fun i => by
      have := z _ (b.orthonormal.ne_zero i)
      rwa [p.ad_scaling_real_extended, orthonormal_iff_ite.1 b.orthonormal, if_pos rfl, mul_one, Complex.ofReal_re] at this
    obtain ⟨d, q⟩ : ∃ d, multiplicative_submultiplicative d b fun i => (ν i).log := ⟨b.toBasis.constr ℂ _, b.toBasis.constr_basis ℂ _⟩
    obtain ⟨h, rfl⟩ := s.property_downward d fun u => LinearMap.ext fun v => eq_sub_of_add_eq (LinearMap.congr_fun₂
      (show B.compl₁₂ d .id + B.compl₁₂ .id d = B.compr₂ d from LinearMap.ext_basis b.toBasis b.toBasis fun i j => by
        show B (d (b i)) (b j) + B (b i) (d (b j)) = d (B (b i) (b j))
        rw [p.transpose_2 q (μ := ν j * ν i) (fun _ => congrArg Real.log) (v := B (b i) (b j)) (by
          rw [G.1, p i, p j, map_smul, map_smul, LinearMap.smul_apply, smul_smul, Complex.ofReal_mul]), q i, q j, map_smul,
          map_smul, LinearMap.smul_apply, Real.log_mul (n0 j).ne' (n0 i).ne', Complex.ofReal_add, add_smul, add_comm]) u v)
    refine ⟨h, ⟨s.inj ((adj h).trans ((LinearMap.isSymmetric_iff_isSelfAdjoint _).1 q.sym)), fun c k => ?_⟩,
      b.toBasis.ext fun i => ?_⟩
    · simpa using p.transpose_2 q (μ := 1) (fun _ => congrArg Real.log) (v := c) (by rw [G.2 c k, Complex.ofReal_one, one_smul])
    · show X (B h) (b i) = g (b i)
      rw [span_of_bilinear_pair _ _ _ (q i), p i, ← Complex.ofReal_exp, Real.exp_log (n0 i)]
  have weighted_matrix_sum : ∀ {T b l} (y : J → E), multiplicative_submultiplicative T b l → ∑ j, (⟪y j, T (y j)⟫_ℂ).re = ∑ i, l i * ∑ j, ‖⟪b i, y j⟫_ℂ‖ ^ 2 := fun y p => by
    simp only [p.product_upper_set, mul_sum]
    exact sum_comm
  obtain ⟨f, hf⟩ : ∃ f : E → ℝ, ∀ h, f h = ∑ j, (⟪x j, X (B h) (x j)⟫_ℂ).re := ⟨_, fun _ => rfl⟩
  have A_factorial_bound : Continuous f := by
    rw [funext hf]
    exact continuous_finsetSum _ fun j _ => Complex.continuous_re.comp (continuous_const.inner (normalized_projection_continuity B _))
  have partial_sum_mul_element : ∀ {h b l}, multiplicative_submultiplicative (B h) b l → ∀ t : ℝ, f (t • h) = real_to_complex (fun i => ∑ j, ‖⟪b i, x j⟫_ℂ‖ ^ 2) l t := fun p t =>
    (hf _).trans (weighted_matrix_sum x (ex t p))
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := (eigenvector_equation B M σ ⊓ main_hypothesis_bundle_derivations_valuations_frobenius B M).exists_isCompl
  have K : IsCompact ((eigenvector_equation B M σ ⊓ Z : Submodule ℝ E) ∩ {h | f h ≤ f 0}) := by
    have := FiniteDimensional.proper ℂ E
    refine annihilator_is_zero ((Submodule.closed_of_finiteDimensional _).inter (isClosed_le A_factorial_bound continuous_const)) (fun h m t t0 t1 =>
      ⟨Submodule.smul_mem _ t m.1, ?_⟩) fun u m => ?_
    · obtain ⟨b, l, p⟩ := closure_transfer_across_spans adj m.1.1.1
      have := height_one_real (l := l) (fun i => sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg ‖⟪b i, x j⟫_ℂ‖) t0 t1
      rw [← partial_sum_mul_element p, ← partial_sum_mul_element p, ← partial_sum_mul_element p, one_smul, zero_smul] at this
      exact this m.2
    · have m1 := (m 1).1
      rw [Nat.cast_one, one_smul] at m1
      obtain ⟨b, l, p⟩ := closure_transfer_across_spans adj m1.1.1
      refine (Submodule.disjoint_def.1 one_point_weighted_sum_probabilistic_independence_bounds.disjoint) u ⟨m1.1, neg_mem_iff.1 (construct_H_from_e.2 (matrix_left_inverse s adj hM (neg_mem m1.1).1 ?_))⟩ m1.2
      rw [← hx, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [← b.sum_repr' (x j)]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases z : ⟪b i, x j⟫_ℂ = 0
      · rw [z, zero_smul]; exact zero_mem _
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨-l i, neg_nonneg.2 (l_fixes_phi_v_u (K := f 0)
        (fun i => sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg ‖⟪b i, x j⟫_ℂ‖) (fun n => (partial_sum_mul_element p n).ge.trans (m n).2)
        (sum_pos' (fun k _ => sq_nonneg ‖⟪b i, x k⟫_ℂ‖) ⟨j, mem_univ j, pow_pos (norm_pos_iff.2 z) 2⟩).ne'), ?_⟩)
      rw [map_neg, LinearMap.neg_apply, p i, Complex.ofReal_neg, neg_smul]
  obtain ⟨p₀, m0, inverse_right_mul_eq_one⟩ := K.exists_isMinOn ⟨0, zero_mem _, le_refl (f 0)⟩ A_factorial_bound.continuousOn
  have h_min_at_p0 : ∀ h ∈ eigenvector_equation B M σ, f p₀ ≤ f h := fun h m => by
    obtain ⟨z, a, q, c, rfl⟩ := Submodule.mem_sup.1 (one_point_weighted_sum_probabilistic_independence_bounds.sup_eq_top.ge (Submodule.mem_top (x := h)))
    have d := (add_mem_cancel_left a.1).1 m
    have : f (z + q) = f q := by
      rw [hf, hf, add_comm z, map_add, span_of_pair _ _ (s.mapped_G_satisfies_condition (d.2 z (construct_H_from_e.1 a.2)))]
      refine sum_congr rfl fun j _ => ?_
      rw [End.mul_apply, span_of_bilinear_pair _ (x j) 0 (by rw [s.swap_flag (s.hV _ (xV j) z (construct_H_from_e.1 a.2)), zero_smul]), Complex.exp_zero, one_smul]
    rw [this]
    exact (le_total (f q) (f 0)).elim (fun o => inverse_right_mul_eq_one ⟨⟨d, c⟩, o⟩) (le_trans m0.2)
  obtain ⟨r, rfl, over_morphism_component_properties⟩ : ∃ r, r + r = p₀ ∧ r ∈ eigenvector_equation B M σ :=
    ⟨(2⁻¹ : ℝ) • p₀, by rw [← add_smul]; norm_num, Submodule.smul_mem _ _ m0.1.1⟩
  obtain ⟨G, y, z⟩ := up r over_morphism_component_properties
  refine ⟨X (B r), X (-B r), by rw [← span_of_pair _ _ (by simp), neg_add_cancel, schwarz_form_and_metric_smoothness], by rw [← span_of_pair _ _ (by simp), add_neg_cancel, schwarz_form_and_metric_smoothness], G,
    fun q m => ?_⟩
  obtain ⟨b, l, p⟩ := closure_transfer_across_spans adj m.1
  rw [weighted_matrix_sum _ p]
  refine minimum_exponential_sum_implies_zero_derivative fun t => ?_
  obtain ⟨G', y', z'⟩ := up _ (Submodule.smul_mem _ t m)
  obtain ⟨h, mul_height_exp_bound_algebraic_dependence_transfer_3, e⟩ := bounded_of_succ (X (B r) * (X (B (t • q)) * X (B r))) (G.mul (G'.mul G)) (fun u v => by
    simp only [End.mul_apply]; rw [y, y', y]) fun v k => by
      rw [End.mul_apply, End.mul_apply, ← y]
      exact z' _ fun o => by simpa [o] using z v k
  have := h_min_at_p0 h mul_height_exp_bound_algebraic_dependence_transfer_3
  rw [hf, hf, e, map_add, span_of_pair _ _ rfl] at this
  refine (weighted_matrix_sum _ (ex 0 p)).ge.trans (le_trans (le_of_eq ?_) (this.trans (Eq.trans ?_ (weighted_matrix_sum _ (ex t p))).le)) <;>
    refine sum_congr rfl fun j _ => ?_
  · rw [zero_smul, map_zero, schwarz_form_and_metric_smoothness, End.one_apply, y, End.mul_apply]
  · rw [y, End.mul_apply, End.mul_apply]

theorem index_type_constructor : main_conjunction_structure B M V := by
  obtain ⟨m, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian V)
  obtain ⟨g, g', i_two_ge_one, inv_gamma_mul_eq_one, G, H⟩ := basis_product s adj hM x hx
  have xV : ∀ j, x j ∈ V := fun j => hx ▸ Submodule.subset_span ⟨j, rfl⟩
  have delta_x_expansion_sum : ∀ v, g' (g v) = v := LinearMap.congr_fun i_two_ge_one
  have delta_eq_difference : ∀ v, g (g' v) = v := LinearMap.congr_fun inv_gamma_mul_eq_one
  have G' : ∀ u v, B u (g' v) = g' (B (g u) v) := fun u v => by rw [← delta_x_expansion_sum (B u (g' v)), G.1, delta_eq_difference]
  have point_y_coordinate : ∀ j c, centralizing_element B M c → B (g (x j)) c = 0 := fun j c k => by rw [← G.2 c k, ← G.1, s.hV _ (xV j) c k, map_zero]
  have inverse_map_roundtrip : ∀ a u v, ⟪B (σ a) u, v⟫_ℂ = ⟪u, B a v⟫_ℂ := fun a u v => by rw [adj]; exact LinearMap.adjoint_inner_left _ _ _
  have mu : ∑ j, B (g (x j)) (σ (g (x j))) = 0 := by
    generalize e : ∑ j, B (g (x j)) (σ (g (x j))) = μ
    have := H μ ⟨by simp only [← e, map_sum, block_extract_lower_right s adj, at_5 s adj], fun c k => by
      rw [← e, map_sum, LinearMap.sum_apply]
      refine sum_eq_zero fun j _ => ?_
      have a : B (σ (g (x j))) c = 0 := by
        rw [← at_5 s adj c]
        exact weight_function_sieve_bilinear_intersection_axioms s adj (by rw [at_5 s adj]; exact point_y_coordinate j _ fun a m => weight_function_sieve_bilinear_intersection_axioms s adj (k _ (hM a m)))
      rw [s.jac, LinearMap.sub_apply, End.mul_apply, End.mul_apply, a, point_y_coordinate j c k, map_zero, map_zero, sub_zero]⟩
    rw [← Complex.re_sum, show ∑ j, ⟪g (x j), B μ (g (x j))⟫_ℂ = ⟪μ, μ⟫_ℂ by
      refine (sum_congr rfl fun j _ => ?_).trans ((sum_inner _ _ _).symm.trans (congrArg (⟪·, μ⟫_ℂ) e))
      rw [s.alt μ, inner_neg_right, ← inverse_map_roundtrip, ← inner_neg_left, ← s.alt]] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((inner_self_eq_norm_sq (𝕜 := ℂ) μ).symm.trans this))
  replace mu := congrArg B mu
  simp only [map_sum, s.jac, map_zero] at mu
  refine ⟨fun c k => ?_, fun W k => ?_⟩
  · have a : ∀ j, B (g (x j)) (g c) = 0 := fun j => by rw [← G.1, k _ (xV j), map_zero]
    have a' : ∀ j, B (g (x j)) (σ (g c)) = 0 := fun j => weight_function_sieve_bilinear_intersection_axioms s adj (double_bracket_vanishes (v := fun j => B (σ (g (x j))) (g c)) (by
      have := congrArg (fun T : End ℂ E => ⟪g c, T (g c)⟫_ℂ) mu
      simpa only [LinearMap.sum_apply, LinearMap.sub_apply, End.mul_apply, a, map_zero, sub_zero, inner_sum, inverse_map_roundtrip,
        LinearMap.zero_apply, inner_zero_right] using this) j)
    have N : ∀ h, σ h = h → (∀ j, B (g (x j)) h = 0) → ∀ a ∈ M, a ∈ exists_le_A_k_R (B (g' h)) ∧ (a ∈ exists_le_A_k_R (B (-g' h)) → B (g' h) a = 0) :=
      fun h e z => by
        obtain ⟨b, l, p⟩ := closure_transfer_across_spans adj e
        refine s.key _ (top (e := fun i => g' (b i)) (l := l) (fun i => by rw [G', delta_eq_difference, p i, map_smul]) fun v =>
          ⟨fun i => ⟪b i, g v⟫_ℂ, by simp only [← map_smul, ← map_sum, b.sum_repr', delta_x_expansion_sum]⟩) ?_
        rw [← hx, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨0, le_rfl, by rw [s.swap_flag (by rw [G', z, map_zero]), Complex.ofReal_zero, zero_smul]⟩
    have N' : ∀ h, σ h = h → (∀ j, B (g (x j)) h = 0) → centralizing_element B M (g' h) := fun h e z a m => s.swap_flag ((N h e z a m).2 (by
      rw [← map_neg]
      exact (N (-h) (by rw [map_neg, e]) (fun j => by rw [map_neg, z, neg_zero]) a m).1))
    intro u m
    have n1 := N' (g c + σ (g c)) (by rw [map_add, at_5 s adj, add_comm]) (fun j => by rw [map_add, a, a', add_zero]) u m
    have shift_two := N' (Complex.I • (g c - σ (g c))) (by rw [map_smulₛₗ, map_sub, at_5 s adj, Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
      (fun j => by rw [map_smul, map_sub, a, a', sub_zero, smul_zero]) u m
    simp only [map_add, map_smul, map_sub, delta_x_expansion_sum, smul_eq_zero, Complex.I_ne_zero, false_or] at n1 shift_two
    linear_combination (norm := module) (2⁻¹ : ℂ) • n1 + (2⁻¹ : ℂ) • shift_two
  · simp only [adj] at mu
    obtain ⟨π, p, q⟩ := transpose_2 mu (W.comap g') fun j w m => by
      rw [Submodule.mem_comap, ← G']; exact k _ (xV j) _ m
    refine ⟨LinearMap.ker (g' * π * g), LinearMap.IsProj.isCompl ⟨fun v => p.1 _, fun w m => ?_⟩, fun u m w z => ?_⟩
    · rw [End.mul_apply, End.mul_apply, p.2 _ (by rwa [Submodule.mem_comap, delta_x_expansion_sum]), delta_x_expansion_sum]
    · rw [← hx] at m
      refine Submodule.span_le (p := (LinearMap.ker (g' * π * g)).comap (B.flip w)) |>.2 ?_ m
      rintro _ ⟨j, rfl⟩
      show g' (π (g (B (x j) w))) = 0
      rw [G.1, q j _ (by rw [← delta_eq_difference (π _), show g' (π (g w)) = 0 from z, map_zero]), map_zero]

omit s adj hM in
theorem with_adjunction {E : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E] (c : InnerProductSpace.Core ℂ E) {B : E →ₗ[ℂ] End ℂ E}
    {M V : Submodule ℂ E} {σ : E →ₛₗ[starRingEnd ℂ] E} (s : braid_structure B M V) (adj : ∀ a u v, c.inner (B (σ a) u) v = c.inner u (B a v))
    (hM : ∀ a ∈ M, σ a ∈ M) : main_conjunction_structure B M V := by
  let _ : NormedAddCommGroup E := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ E := .ofCore c.toCore
  exact index_type_constructor s (fun a => (LinearMap.eq_adjoint_iff _ _).2 (adj a)) hM

end almost_complex_lattice_automorphic.spectral_decomposition_core.auto_prop
