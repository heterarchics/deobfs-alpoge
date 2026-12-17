import Proofs.theta_approximation_bounds
import Proofs.quasi_parallelogram_law
import Proofs.character_approximation_invariance

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two zeta_measure_structure)
variable {g r : ℕ}

def pp : lie_algebra_basis_structure (g + r) →ₗ[ℤ] lie_algebra_basis_structure g := LinearMap.funLeft ℤ ℤ fun i => g_inverse_lipschitz g r (.inl i)
def lw_from_8 : lie_algebra_basis_structure (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => g_inverse_lipschitz g r (.inr (.inl j))
def wt : lie_algebra_basis_structure (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => g_inverse_lipschitz g r (.inr (.inr j))
def embed_torsion (g : ℕ) (w : Fin r → ℤ) : lie_algebra_basis_structure (g + r) := Sum.elim 0 (Sum.elim 0 w) ∘ (g_inverse_lipschitz g r).symm
lemma end_ext {x y : lie_algebra_basis_structure (g + r)} (h1 : pp x = pp y) (h2 : lw_from_8 x = lw_from_8 y) (h3 : wt x = wt y) : x = y := by
  ext i
  obtain ⟨i | j | j, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  exacts [congrFun h1 i, congrFun h2 j, congrFun h3 j]
@[simp] lemma proj_free_of_inl (a : lie_algebra_basis_structure g) : pp (p_is_unit a : lie_algebra_basis_structure (g + r)) = a := by ext i; simp [pp, p_is_unit]
@[simp] lemma torsion1_of_inl_zero (a : lie_algebra_basis_structure g) : lw_from_8 (p_is_unit a : lie_algebra_basis_structure (g + r)) = 0 := by ext i; simp [lw_from_8, p_is_unit]
@[simp] lemma torsion2_of_inl_zero (a : lie_algebra_basis_structure g) : wt (p_is_unit a : lie_algebra_basis_structure (g + r)) = 0 := by ext i; simp [wt, p_is_unit]
@[simp] lemma proj_free_of_embed_zero (w : Fin r → ℤ) : pp (embed_torsion g w) = 0 := by ext i; simp [pp, embed_torsion]
@[simp] lemma torsion1_of_embed_zero (w : Fin r → ℤ) : lw_from_8 (embed_torsion g w) = 0 := by ext i; simp [lw_from_8, embed_torsion]
@[simp] lemma torsion2_of_embed_id (w : Fin r → ℤ) : wt (embed_torsion g w) = w := by ext i; simp [wt, embed_torsion]
lemma low_as_pi_single (j : Fin r) : low ℤ g j = Pi.single (g_inverse_lipschitz g r (.inr (.inl j))) 1 := rfl
@[simp] lemma proj_free_of_low_zero (j : Fin r) : pp (low ℤ g j) = 0 := by ext i; simp [pp, low_as_pi_single]
@[simp] lemma torsion2_of_low_zero (j : Fin r) : wt (low ℤ g j) = 0 := by ext i; simp [wt, low_as_pi_single]
@[simp] lemma torsion1_of_low_single (j : Fin r) : lw_from_8 (low ℤ g j) = Pi.single j 1 := by ext i; simp [lw_from_8, low_as_pi_single, Pi.single_apply]
lemma inclusion_additive (a b : lie_algebra_basis_structure g) : (p_is_unit (a + b) : lie_algebra_basis_structure (g + r)) = p_is_unit a + p_is_unit b := end_ext (by simp) (by simp) (by simp)
lemma embedding_preserves_subtraction_trace_identities_and_valuation_bounds (a b : lie_algebra_basis_structure g) : (p_is_unit (a - b) : lie_algebra_basis_structure (g + r)) = p_is_unit a - p_is_unit b := end_ext (by simp) (by simp) (by simp)
lemma embedding_preserves_negation (a : lie_algebra_basis_structure g) : (p_is_unit (-a) : lie_algebra_basis_structure (g + r)) = -p_is_unit a := end_ext (by simp) (by simp) (by simp)
lemma embedding_preserves_zero_trace_identities_and_valuation_bounds : (p_is_unit 0 : lie_algebra_basis_structure (g + r)) = 0 := end_ext (by simp) (by simp) (by simp)
lemma inclusion_smul (k : ℤ) (a : lie_algebra_basis_structure g) : (p_is_unit (k • a) : lie_algebra_basis_structure (g + r)) = k • p_is_unit a :=
  end_ext (by rw [map_smul, proj_free_of_inl, proj_free_of_inl]) (by rw [map_smul, torsion1_of_inl_zero, torsion1_of_inl_zero, smul_zero])
    (by rw [map_smul, torsion2_of_inl_zero, torsion2_of_inl_zero, smul_zero])
lemma pairing_decomposition_trace_identities_and_valuation_bounds (x y : lie_algebra_basis_structure (g + r)) : closure_transfer_across_spans x y = closure_transfer_across_spans (pp x) (pp y) + (wt x ⬝ᵥ lw_from_8 y - lw_from_8 x ⬝ᵥ wt y) := by
  rw [span_mutual_containment_equality, span_mutual_containment_equality, Fin.sum_univ_add, dotProduct, dotProduct, ← Finset.sum_sub_distrib]; rfl
lemma pairing_embedding_left_adjunction (a : lie_algebra_basis_structure g) (y : lie_algebra_basis_structure (g + r)) : closure_transfer_across_spans (p_is_unit a) y = closure_transfer_across_spans a (pp y) := by simp [pairing_decomposition_trace_identities_and_valuation_bounds]
lemma pairing_embedding_right_adjunction (a : lie_algebra_basis_structure g) (y : lie_algebra_basis_structure (g + r)) : closure_transfer_across_spans y (p_is_unit a) = closure_transfer_across_spans (pp y) a := by simp [pairing_decomposition_trace_identities_and_valuation_bounds]

structure theta_function_properties_trace_identities_and_valuation_bounds {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : lie_algebra_basis_structure (g + r) → F) : Prop where
  pure : zeta_measure_structure h ζ fun a => u (p_is_unit a)
  even : ∀ a, u (-a) = u a
  affine_transform : ∀ a n, u (a + (2 * h) • p_is_unit n) = ζ (4 * h ^ 2 * reindexed_product_function n + 2 * h * closure_transfer_across_spans (p_is_unit n) a) * u a
  low : ∀ a d, pp d = 0 → wt d = 0 → u (a + d) = ζ (closure_transfer_across_spans d a) * u a
  base_case_trivial_2 : ∃ s : (fin_g_coproduct g → Fin 2) → ℤ, ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ e : fin_g_coproduct g → Fin 2, ζ (4 * h ^ 2 * s e + 2 * h * closure_transfer_across_spans y (p_is_unit (unit_factor_of_two e))) *
      (u (a + y + h • p_is_unit (unit_factor_of_two e)) * u (b + y + h • p_is_unit (unit_factor_of_two e)) * u (c + y + h • p_is_unit (unit_factor_of_two e)) * u (d + y + h • p_is_unit (unit_factor_of_two e)))
def nondegenerate_shift {F : Type} [CommRing F] (h : ℤ) (u : lie_algebra_basis_structure (g + r) → F) : Prop := ∀ a, ∃ e, u (a + h • p_is_unit e) ≠ 0

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : lie_algebra_basis_structure (g + r) → F}
lemma finSuccEquiv_degree_bounded (S : theta_function_transformation_structure h ζ u) : theta_function_properties_trace_identities_and_valuation_bounds h ζ u := by
  refine ⟨S.pure, S.even, S.affine_transform, fun a d h1 h2 => ?_, 0, by simpa using S.base_case_trivial_2⟩
  have z : ∀ x y : lie_algebra_basis_structure (g + r), pp x = 0 → wt x = 0 → wt y = 0 → closure_transfer_across_spans x y = 0 := fun x y a b c => by simp [pairing_decomposition_trace_identities_and_valuation_bounds, a, b, c]
  let H : AddSubgroup (lie_algebra_basis_structure (g + r)) :=
    { carrier := {d | pp d = 0 ∧ wt d = 0 ∧ ∀ a, u (a + d) = ζ (closure_transfer_across_spans d a) * u a}
      zero_mem' := ⟨by simp, by simp, fun a => by simp [S.pure.z0]⟩
      add_mem' := by
        rintro x y ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ ⟨one_le_y_x, y2, h_zero_set_cover⟩
        refine ⟨by simp [x1, one_le_y_x], by simp [c0_prime_bound, y2], fun a => ?_⟩
        rw [← add_assoc, h_zero_set_cover, n0_times_c0_cubed_bound, symplectic_form_add_right_valuation_gauss_sum_transcendence, z y x one_le_y_x y2 c0_prime_bound, add_zero, symplectic_form_add_left_valuation_gauss_sum_transcendence, S.pure.add_bound_bounded_arithmetic_instances_2]; ring
      neg_mem' := by
        rintro x ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound⟩
        refine ⟨by simp [x1], by simp [c0_prime_bound], fun a => ?_⟩
        rw [← S.even, neg_add, neg_neg, n0_times_c0_cubed_bound, S.even, symplectic_form_neg_right, symplectic_form_neg_left] }
  have e : d = ∑ j, lw_from_8 d j • low ℤ g j := end_ext
    (by simp only [map_sum, map_smul, proj_free_of_low_zero, smul_zero, Finset.sum_const_zero, h1])
    (by simp only [map_sum, map_smul, torsion1_of_low_single]; exact pi_eq_sum_univ' _)
    (by simp only [map_sum, map_smul, torsion2_of_low_zero, smul_zero, Finset.sum_const_zero, h2])
  have : d ∈ H := e ▸ sum_mem fun j _ => zsmul_mem (⟨proj_free_of_low_zero j, torsion2_of_low_zero j, fun a => S.low a j⟩ : low ℤ g j ∈ H) _
  exact this.2.2 a
lemma theta_function_properties_trace_identities_and_valuation_bounds.mem_open_map_mul (S : theta_function_properties_trace_identities_and_valuation_bounds h ζ u) (a : lie_algebra_basis_structure (g + r)) {d : lie_algebra_basis_structure (g + r)} (n : lie_algebra_basis_structure g) (h1 : pp d = (4 * h) • n) (h2 : wt d = 0) :
    u (a + d) = ζ (closure_transfer_across_spans d a) * u a := by
  have e : a + d = a + (d - (4 * h) • p_is_unit n) + (2 * h) • p_is_unit ((2 : ℤ) • n) := by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module
  have p : pp (d - (4 * h) • p_is_unit n) = 0 := by rw [map_sub, map_smul, proj_free_of_inl, h1, sub_self]
  rw [e, S.affine_transform, S.low _ _ p (by rw [map_sub, map_smul, torsion2_of_inl_zero, h2, smul_zero, sub_zero]), ← mul_assoc, ← S.pure.add_bound_bounded_arithmetic_instances_2,
    tensor_product_smul_compat, symplectic_form_add_right_valuation_gauss_sum_transcendence, pairing_embedding_left_adjunction _ (_ - _), p]
  congr 1
  refine zeta_periodic_mod S.pure (2 * reindexed_product_function n) ?_
  simp only [inclusion_smul, symplectic_form_sub_left, symplectic_form_smul_left_valuation_gauss_sum_transcendence, symplectic_form_zero_right_arg]; ring
lemma theta_function_properties_trace_identities_and_valuation_bounds.map {F' : Type} [CommRing F'] (S : theta_function_properties_trace_identities_and_valuation_bounds h ζ u) (f : F →+* F') : theta_function_properties_trace_identities_and_valuation_bounds h (fun n => f (ζ n)) fun a => f (u a) :=
  ⟨structure_map_ring_hom S.pure f, fun a => by simp only [S.even], fun a n => by simp only [S.affine_transform, map_mul],
    fun a d h1 h2 => by simp only [S.low a d h1 h2, map_mul], S.base_case_trivial_2.imp fun s R a b c d y e => by
      simpa only [map_mul, map_pow, map_sum, map_ofNat] using congrArg f (R a b c d y e)⟩
lemma theta_function_properties_trace_identities_and_valuation_bounds.preimage_2 {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : theta_function_properties_trace_identities_and_valuation_bounds h (fun n => f (ζ n)) fun a => f (u a)) : theta_function_properties_trace_identities_and_valuation_bounds h ζ u :=
  ⟨structure_of_map_injective f hf S.pure, fun a => hf (S.even a), fun a n => hf (by simpa only [map_mul] using S.affine_transform a n),
    fun a d h1 h2 => hf (by simpa only [map_mul] using S.low a d h1 h2), S.base_case_trivial_2.imp fun s R a b c d y e =>
      hf (by simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)⟩
lemma theta_function_properties_trace_identities_and_valuation_bounds.smul (S : theta_function_properties_trace_identities_and_valuation_bounds h ζ u) (κ : F) : theta_function_properties_trace_identities_and_valuation_bounds h ζ fun a => κ * u a :=
  ⟨structure_scale_u S.pure κ, fun a => by simp only [S.even], fun a n => by simp only [S.affine_transform]; ring,
    fun a d h1 h2 => by simp only [S.low a d h1 h2]; ring, S.base_case_trivial_2.imp fun s R a b c d y e => by
      have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
      simp only [Finset.mul_sum] at this
      exact Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))⟩
lemma nondegenerate_shift.nondegenerate_implies_pure (H : nondegenerate_shift h u) : matrix_quadratic_form_bounds.number_theoretic_transfer.nonvanishing_on_set_homogeneous_polynomial_nonvanishing h fun a => u (p_is_unit a) := fun a => (H (p_is_unit a)).imp fun m hm => by
  simpa only [inclusion_additive, inclusion_smul] using hm
end ring

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
structure bounded_degree_condition_witness_weighted_valuation (h : ℤ) (φ ψ : lie_algebra_basis_structure (g + r) → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  low : ∀ a d, pp d = 0 → wt d = 0 → φ (a + d) = φ a
  base_case_trivial_2 : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : lie_algebra_basis_structure g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • p_is_unit m) * φ (b + y + h • p_is_unit m) * φ (c + y + h • p_is_unit m) * φ (d + y + h • p_is_unit m)
  le : ∀ a m, φ (a + h • p_is_unit m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • p_is_unit m) = ψ a
  ne : ∀ a, ψ a ≠ 0
variable {h l : ℤ} {φ ψ : lie_algebra_basis_structure (g + r) → Γ}
lemma bounded_degree_condition_witness_weighted_valuation.r_le_f_r (T : bounded_degree_condition_witness_weighted_valuation h φ ψ) (a b : lie_algebra_basis_structure (g + r)) (m : lie_algebra_basis_structure g) (e : b = a + h • p_is_unit m) : φ b ≤ ψ a := e ▸ T.le a m
lemma bounded_degree_condition_witness_weighted_valuation.phi_le_psi_of_neg_shift (T : bounded_degree_condition_witness_weighted_valuation h φ ψ) (a b : lie_algebra_basis_structure (g + r)) (m : lie_algebra_basis_structure g) (e : b = -(a + h • p_is_unit m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma bounded_degree_condition_witness_weighted_valuation.affine_transform (T : bounded_degree_condition_witness_weighted_valuation h φ ψ) (a : lie_algebra_basis_structure (g + r)) (n : lie_algebra_basis_structure g) : ψ (a + h • p_is_unit n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • p_is_unit n)
    rw [← hm]; exact T.r_le_f_r _ _ (n + m) (by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.r_le_f_r _ _ (m - n) (by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module)
lemma bounded_degree_condition_witness_weighted_valuation.neg_2 (T : bounded_degree_condition_witness_weighted_valuation h φ ψ) (a : lie_algebra_basis_structure (g + r)) : ψ (-a) = ψ a := by
  have : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨m, hm⟩ := T.ex (-a)
    rw [← hm]; exact T.phi_le_psi_of_neg_shift _ _ (-m) (by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module)
  exact le_antisymm (this a) (by simpa using this (-a))
lemma bounded_degree_condition_witness_weighted_valuation.congr (T : bounded_degree_condition_witness_weighted_valuation h φ ψ) {a b : lie_algebra_basis_structure (g + r)} (h1 : pp a = pp b) (h2 : wt a = wt b) : ψ a = ψ b := by
  have : ∀ a b, pp a = pp b → wt a = wt b → ψ a ≤ ψ b := fun a b h1 h2 => by
    obtain ⟨m, hm⟩ := T.ex a
    rw [← hm, ← T.low _ (b - a) (by rw [map_sub, h1, sub_self]) (by rw [map_sub, h2, sub_self])]
    exact T.r_le_f_r _ _ m (by module)
  exact le_antisymm (this a b h1 h2) (this b a h1.symm h2.symm)
lemma bounded_degree_condition_witness_weighted_valuation.psi_product_inequality (T : bounded_degree_condition_witness_weighted_valuation (2 * l) φ ψ) (X Y : lie_algebra_basis_structure (g + r)) (s : lie_algebra_basis_structure g) :
    (ψ (X + l • p_is_unit s) * ψ (Y + l • p_is_unit s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • p_is_unit s)
  obtain ⟨shift_two, h2⟩ := T.ex (Y + l • p_is_unit s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • p_is_unit s + (2 * l) • p_is_unit n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • p_is_unit s + (2 * l) • p_is_unit shift_two := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.base_case_trivial_2 p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.r_le_f_r 0 (p + -p + (2 * l) • p_is_unit m) m (by module)
  have e2 := T.phi_le_psi_of_neg_shift (X - Y) (q + -p + (2 * l) • p_is_unit m) (n1 - shift_two - m) (by rw [hp, hq]; (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module)
  have g_inverse_lipschitz := T.phi_le_psi_of_neg_shift (X + Y) (-q + -p + (2 * l) • p_is_unit m) (s + n1 + shift_two - m) (by rw [hp, hq]; (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module)
  calc _ = ψ (X + l • p_is_unit s) * ψ (X + l • p_is_unit s) * ψ (Y + l • p_is_unit s) * ψ (Y + l • p_is_unit s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2)                   g_inverse_lipschitz
    _ = _ := by ac_rfl
lemma bounded_degree_condition_witness_weighted_valuation.diagonal_torus_element_root_group_frobenius (T : bounded_degree_condition_witness_weighted_valuation (2 * l) φ ψ) (X Y : lie_algebra_basis_structure (g + r)) :
    ∃ s : lie_algebra_basis_structure g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • p_is_unit s) * ψ (Y + l • p_is_unit s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨double_poly_map, h2⟩ := T.ex (X - Y)
  obtain ⟨ad_J_is_idempotent_cubed, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + double_poly_map + (2 : ℤ) • ad_J_is_idempotent_cubed := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.base_case_trivial_2 (X + Y + (2 * l) • p_is_unit m1) (X - Y + (2 * l) • p_is_unit double_poly_map) (0 + (2 * l) • p_is_unit ad_J_is_idempotent_cubed)
    (0 + (2 * l) • p_is_unit ad_J_is_idempotent_cubed) (-X - l • p_is_unit s) (by rw [hs]; (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module)
  rw [h1, h2, h3] at hm
  refine ⟨s, le_antisymm (hm.trans ?_) (T.psi_product_inequality X Y s)⟩
  have e1 := T.r_le_f_r (Y + l • p_is_unit s) (X + Y + (2 * l) • p_is_unit m1 + (-X - l • p_is_unit s) + (2 * l) • p_is_unit m) (m1 + m - s) (by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module)
  have e2 := T.phi_le_psi_of_neg_shift (Y + l • p_is_unit s) (X - Y + (2 * l) • p_is_unit double_poly_map + (-X - l • p_is_unit s) + (2 * l) • p_is_unit m) (-double_poly_map - m) (by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module)
  have g_inverse_lipschitz := T.phi_le_psi_of_neg_shift (X + l • p_is_unit s) (0 + (2 * l) • p_is_unit ad_J_is_idempotent_cubed + (-X - l • p_is_unit s) + (2 * l) • p_is_unit m) (-ad_J_is_idempotent_cubed - m) (by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module)
  calc _ ≤ ψ (Y + l • p_is_unit s) * ψ (Y + l • p_is_unit s) * ψ (X + l • p_is_unit s) * ψ (X + l • p_is_unit s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) g_inverse_lipschitz) g_inverse_lipschitz
    _ = _ := by rw [sq]; ac_rfl

lemma bounded_degree_condition_witness_weighted_valuation.matrix_image (T : bounded_degree_condition_witness_weighted_valuation (2 * l) φ ψ) (hl : Odd l) (p_adic_prime_nonzero : 0 < l) (q : lie_algebra_basis_structure (g + r)) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, (∃ n : ℤ, ψ (l • p_is_unit c) ^ e = t ^ n) ∧ ∃ n : ℤ, ψ (l • p_is_unit c + l • q) ^ e = t ^ n) :
    ∃ D : ℕ, 0 < D ∧ ∀ a (μ : ℤ), |μ| ≤ l → ∃ k : ℤ, ψ (p_is_unit a + μ • q) ^ (D * e) = t ^ k := by
  obtain ⟨k, hk⟩ := hl
  let H := (Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)
  let p : lie_algebra_basis_structure (g + r) → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (T.ne a))
  have p1 : ∀ a, (∃ n : ℤ, ψ a ^ e = t ^ n) → p a = 1 := fun a ⟨n, hn⟩ =>
    (QuotientGroup.eq_one_iff _).2 ⟨n, by ext; simpa using hn.symm⟩
  have p0 : p 0 = 1 := p1 0 (by simpa [embedding_preserves_zero_trace_identities_and_valuation_bounds] using (hc 0).1)
  obtain ⟨D, hD, hp⟩ := valuation_integral_basis_existence (fun a : lie_algebra_basis_structure g × Set.Icc (-l) l => Additive.ofMul (p (p_is_unit a.1 + a.2.1 • q)))
    ((Set.finite_iUnion fun μ : Set.Icc (-l) l => periodic_function_finite_range (fun a => Additive.ofMul (p (p_is_unit a + μ.1 • q)))
      (N := 2 * l) (by omega) fun a n => by
        have : p_is_unit (a + (2 * l) • n) + μ.1 • q = p_is_unit a + μ.1 • q + (2 * l) • p_is_unit n := by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module
        simp only [p, this, T.affine_transform]).subset (by rintro _ ⟨a, rfl⟩; exact Set.mem_iUnion.2 ⟨a.2, a.1, rfl⟩)) (by
      rintro ⟨a, μ, h1, h2⟩
      obtain ⟨ν, δ, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound, product_bound_cubic_analytic_iteration_bounds⟩ : ∃ ν δ : ℤ, μ = 2 * ν + δ ∧ -l ≤ ν ∧ ν ≤ l ∧ -l ≤ ν + δ ∧ ν + δ ≤ l ∧
          p (l • p_is_unit a + δ • q) = 1 := by
        obtain ⟨ν, e | e⟩ := Int.even_or_odd' μ
        · exact ⟨ν, 0, by omega, by omega, by omega, by omega, by omega, p1 _ (by simpa using (hc a).1)⟩
        · exact ⟨ν - k, l, by omega, by omega, by omega, by omega, by omega, p1 _ (hc a).2⟩
      obtain ⟨s, hs⟩ := T.diagonal_torus_element_root_group_frobenius ((l - k) • p_is_unit a + (ν + δ) • q) ((-k) • p_is_unit a + ν • q)
      have e1 : (l - k) • p_is_unit a + (ν + δ) • q + ((-k) • p_is_unit a + ν • q) = p_is_unit a + μ • q := by rw [n1, hk]; module
      have e2 : (l - k) • p_is_unit a + (ν + δ) • q - ((-k) • p_is_unit a + ν • q) = l • p_is_unit a + δ • q := by module
      have g_inverse_lipschitz : (l - k) • p_is_unit a + (ν + δ) • q + l • p_is_unit s = p_is_unit ((l - k) • a + l • s) + (ν + δ) • q := by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module
      have eventually_property_c_at_top : (-k) • p_is_unit a + ν • q + l • p_is_unit s = p_is_unit ((-k) • a + l • s) + ν • q := by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module
      rw [e1, e2, g_inverse_lipschitz, eventually_property_c_at_top] at hs
      refine ⟨⟨(l - k) • a + l • s, ν + δ, square_cubic_bound, triple_product_cubic_bound⟩, ⟨(-k) • a + l • s, ν, shift_two, degree_triple⟩, ?_⟩
      have : p (p_is_unit a + μ • q) * p (l • p_is_unit a + δ • q) * p 0 * p 0 =
          (p (p_is_unit ((l - k) • a + l • s) + (ν + δ) • q) * p (p_is_unit ((-k) • a + l • s) + ν • q)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext
        simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] using hs
      rw [product_bound_cubic_analytic_iteration_bounds, p0, mul_one, mul_one, mul_one] at this
      change Additive.ofMul (p (p_is_unit a + μ • q)) = _
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul])
  refine ⟨D, hD.pos, fun a μ hμ => ?_⟩
  have := hp ⟨a, μ, abs_le.1 hμ⟩
  rw [← ofMul_pow, ofMul_eq_zero] at this
  obtain ⟨k, hk⟩ : Units.mk0 _ (T.ne (p_is_unit a + μ • q)) ^ D ∈ H :=
    (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]
  simpa only [Units.val_zpow_eq_zpow_val, powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0] using this.symm

lemma bounded_degree_condition_witness_weighted_valuation.shift (T : bounded_degree_condition_witness_weighted_valuation (2 * l) φ ψ) (p_adic_prime_nonzero : l ≠ 0) (G : ∀ a, ψ (p_is_unit a) = 1) (P : lie_algebra_basis_structure (g + r)) (a : lie_algebra_basis_structure g) :
    ψ (P + p_is_unit a) = ψ P := by
  have z : ψ 0 = 1 := embedding_preserves_zero_trace_identities_and_valuation_bounds (g := g) (r := r) ▸ G 0
  obtain ⟨b, hb⟩ := finite_family_valuation_bounded (fun a => ψ (P + p_is_unit a)) (N := 2 * l) (by omega) fun a n => by
    rw [inclusion_additive, inclusion_smul, ← add_assoc, T.affine_transform]
  have k : ∀ a, ψ (P + p_is_unit a) = ψ (P + p_is_unit b) := fun a => by
    have := T.psi_product_inequality (P + p_is_unit b) (p_is_unit (a - b)) 0
    rw [embedding_preserves_zero_trace_identities_and_valuation_bounds, smul_zero, add_zero, add_zero, G, z, mul_one, mul_one, mul_one, sq,
      show P + p_is_unit b + p_is_unit (a - b) = P + p_is_unit a by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module, show P + p_is_unit b - p_is_unit (a - b) = P + p_is_unit (b - (a - b)) by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module] at this
    exact le_antisymm (hb a) (le_of_mul_le_mul_right (this.trans (mul_le_mul' le_rfl (hb _))) (zero_lt_iff.2 (T.ne _)))
  rw [k a, ← k 0, embedding_preserves_zero_trace_identities_and_valuation_bounds, add_zero]
lemma bounded_degree_condition_witness_weighted_valuation.wt_eq (T : bounded_degree_condition_witness_weighted_valuation (2 * l) φ ψ) (p_adic_prime_nonzero : l ≠ 0) (G : ∀ a, ψ (p_is_unit a) = 1) {a b : lie_algebra_basis_structure (g + r)} (h : wt a = wt b) :
    ψ a = ψ b := by
  rw [← T.shift p_adic_prime_nonzero G b (pp a - pp b)]
  exact T.congr (by simp) (by simp [h])
lemma bounded_degree_condition_witness_weighted_valuation.neg_j_times_tau (T : bounded_degree_condition_witness_weighted_valuation (2 * l) φ ψ) (p_adic_prime_nonzero : l ≠ 0) (G : ∀ a, ψ (p_is_unit a) = 1) : quasi_parallelogram_law (fun a => theta_log_map (ψ a)) 0 := by
  have z : ψ 0 = 1 := embedding_preserves_zero_trace_identities_and_valuation_bounds (g := g) (r := r) ▸ G 0
  have k : ∀ P Q, theta_log_map (ψ (P + Q)) + theta_log_map (ψ (P - Q)) = theta_log_map (ψ P) + theta_log_map (ψ P) + theta_log_map (ψ Q) + theta_log_map (ψ Q) := fun P Q => by
    obtain ⟨s, hs⟩ := T.diagonal_torus_element_root_group_frobenius P Q
    rw [← inclusion_smul, T.shift p_adic_prime_nonzero G, T.shift p_adic_prime_nonzero G, z, mul_one, mul_one] at hs
    rw [← valuation_to_additive_mul (T.ne _) (T.ne _), hs, sub_measure_pow_scaling (mul_ne_zero (T.ne _) (T.ne _)), valuation_to_additive_mul (T.ne _) (T.ne _)]; module
  exact ⟨le_rfl, fun a => by rw [T.neg_2], fun P Q => by rw [k, zero_add], fun P Q => by rw [k, zero_add]⟩
lemma bounded_degree_condition_witness_weighted_valuation.pow (T : bounded_degree_condition_witness_weighted_valuation (2 * l) φ ψ) (p_adic_prime_nonzero : l ≠ 0) (G : ∀ a, ψ (p_is_unit a) = 1) (P : lie_algebra_basis_structure (g + r)) (n : ℕ) :
    ψ ((n : ℤ) • P) = ψ P ^ n ^ 2 := by
  have n0 := pow_ne_zero (n ^ 2) (T.ne P)
  rw [natCast_zsmul]
  apply le_antisymm
  · rw [← log_bound_by_cubic (T.ne _) n0, sub_measure_pow_scaling (T.ne P)]; simpa using (T.neg_j_times_tau p_adic_prime_nonzero G).mul P n
  · rw [← log_bound_by_cubic n0 (T.ne _), sub_measure_pow_scaling (T.ne P)]; simpa using (T.neg_j_times_tau p_adic_prime_nonzero G).neg_2.mul P n
def indicator_index (o : optional_ordered_pair r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
lemma indicator_cast_eq (o : optional_ordered_pair r) (j : Fin r) : (indicator_index o j : ℚ) = fin_enum_to_poly_ring o j := by
  rcases o with _ | p <;> simp [indicator_index, fin_enum_to_poly_ring]
lemma indicator_single_exists (i : Fin r) : ∃ o, indicator_index o = Pi.single i 1 := ⟨some ⟨(i, i), le_rfl⟩, by ext j; simp [indicator_index, Pi.single_apply]⟩
lemma exists_single_sum_decomposition {i i' : Fin r} (h : i ≠ i') : ∃ o, indicator_index o = Pi.single i 1 + Pi.single i' 1 := by
  wlog c : i ≤ i' generalizing i i'
  · rw [add_comm]; exact this h.symm (le_of_not_ge c)
  refine ⟨some ⟨(i, i'), c⟩, ?_⟩
  ext j
  by_cases a : j = i <;> by_cases b : j = i' <;> simp_all [indicator_index, Pi.single_apply]
lemma bounded_degree_condition_witness_weighted_valuation.all (T : bounded_degree_condition_witness_weighted_valuation (2 * l) φ ψ) (p_adic_prime_nonzero : l ≠ 0) (G : ∀ a, ψ (p_is_unit a) = 1) (G' : ∀ o, ψ (embed_torsion g (indicator_index o)) = 1)
    (a : lie_algebra_basis_structure (g + r)) : ψ a = 1 := by
  have Q := T.neg_j_times_tau p_adic_prime_nonzero G
  have h1 : ∀ i, theta_log_map (ψ (embed_torsion g (Pi.single i 1))) = 0 := fun i => by
    obtain ⟨o, e⟩ := indicator_single_exists i; rw [← e, G', theta_constant_function_zero]
  have h2 : ∀ i i', i ≠ i' → theta_log_map (ψ (embed_torsion g (Pi.single i 1) + embed_torsion g (Pi.single i' 1))) = 0 := fun i i' c => by
    obtain ⟨o, e⟩ := exists_single_sum_decomposition c
    rw [T.wt_eq p_adic_prime_nonzero G (b := embed_torsion g (indicator_index o)) (by simp [e]), G', theta_constant_function_zero]
  rw [T.wt_eq p_adic_prime_nonzero G (b := ∑ i, wt a i • embed_torsion g (Pi.single i 1)) (by
    simp only [map_sum, map_smul, torsion2_of_embed_id]; exact pi_eq_sum_univ' _)]
  apply le_antisymm
  · rw [← log_bound_by_cubic (T.ne _) one_ne_zero, theta_constant_function_zero]
    simpa only [add_zero, smul_zero] using Q.height_sum_le_bounded_arithmetic_instances_3 _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)
  · rw [← log_bound_by_cubic one_ne_zero (T.ne _), theta_constant_function_zero, ← neg_nonpos]
    simpa only [add_zero, smul_zero] using Q.neg_2.height_sum_le_bounded_arithmetic_instances_3 _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)

variable {F : Type} [Field F] (v : Valuation F Γ) {ζ : ℤ → F} {u : lie_algebra_basis_structure (g + r) → F}
lemma theta_function_properties_trace_identities_and_valuation_bounds.witt_vector_twist (S : theta_function_properties_trace_identities_and_valuation_bounds h ζ u) (H : nondegenerate_shift h u) (h0 : h ≠ 0) (h2 : v 2 = 1) : ∃ ψ, bounded_degree_condition_witness_weighted_valuation h (fun a => v (u a)) ψ := by
  have z := valuation_of_zeta_is_one v S.pure h0
  choose m hm using fun a => finite_family_valuation_bounded (fun m => v (u (a + h • p_is_unit m))) (N := 2) (by norm_num) fun m n => by
    have : a + h • p_is_unit (m + (2 : ℤ) • n) = a + h • p_is_unit m + (2 * h) • p_is_unit n := by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]); module
    rw [this, S.affine_transform, map_mul, z, one_mul]
  refine ⟨fun a => v (u (a + h • p_is_unit (m a))), fun a => by rw [S.even], fun a d h1 h2 => by
    rw [S.low a d h1 h2, map_mul, z, one_mul], fun a b c d y e => ?_, hm, fun a => ⟨m a, rfl⟩, fun a e => ?_⟩
  · obtain ⟨m, hm⟩ := Finite.exists_max fun m : fin_g_coproduct g → Fin 2 => v (u (a + y + h • p_is_unit (unit_factor_of_two m))) *
      v (u (b + y + h • p_is_unit (unit_factor_of_two m))) * v (u (c + y + h • p_is_unit (unit_factor_of_two m))) * v (u (d + y + h • p_is_unit (unit_factor_of_two m)))
    refine ⟨unit_factor_of_two m, ?_⟩
    have := congrArg v (S.base_case_trivial_2.choose_spec a b c d y e)
    simp only [map_mul, map_pow, h2, one_pow, one_mul] at this
    rw [this]
    refine v.map_sum_le fun i _ => ?_
    simp only [map_mul, z, one_mul]
    exact hm i
  · obtain ⟨k, hk⟩ := H a
    exact hk (by simpa using (hm a k).trans e.le)
end trop

end theta_series_lie_algebra.valuation_gauss_sum_transcendence
