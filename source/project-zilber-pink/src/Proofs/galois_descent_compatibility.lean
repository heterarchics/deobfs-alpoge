import Proofs.weighted_matrix_orthogonality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Finset data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Complex
open matrix_degree_bounded (Frame refined_local_solution_data Over multiplier_structure transpose_2 le_pow_base_bound)
open filtration_structure_module_map_teichmuller_2 (p_adic_data_structure lift_compatibility_condition symplectic_change_of_basis)

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : p_adic_data_structure D C p) {R : Type} [CommRing R] {M M' M'' d : ℕ} {y : vec_2 D.n ℝ}
abbrev cast_to_complex (x : R →+* e.w.V) : R →+* ℂ := e.w.V.subtype.comp x
abbrev reindexed_product_function : ℂ →+* ℂ := e.v.σ.toRingHom
def hypothesis_structure_nonzero_weights (k : sq_matrix e.s.N ℂ) : Prop := step_function_structure_entropy_decomposition_determinant e.s.w k ∧ integral_matrix e.v k ∧ ∃ k', integral_matrix e.v k' ∧ k' * k = 1
def quaternion_lie_algebra_lift (a : refined_local_solution_data e.w C e.s M) (x : a.R →+* e.w.V) : sq_matrix e.s.m ℂ := (of fun i j => a.A i (e.s.low j).1).map (cast_to_complex e x)
def is_special_element_def (a : refined_local_solution_data e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R) : sq_matrix e.s.m ℂ := (of fun i j => a.d i (f j)).map (cast_to_complex e x)
structure is_compatible_galois_descent_and_valuation_bounds (a : refined_local_solution_data e.w C e.s M) (b : refined_local_solution_data e.w C e.s M') (x : a.R →+* e.w.V) (η : b.R →+* a.R) (k : sq_matrix e.s.N ℂ) : Prop where
  h_mu_property : hypothesis_structure_nonzero_weights e k
  b_jacobi_identity : is_special_element_def e a x (fun j => η (b.t j)) * quaternion_lie_algebra_lift e b (x.comp η) = quaternion_lie_algebra_lift e a x * (fromBlocks_2 e.s.low k)ᵀ
  fr : ∀ ξ G G', e.ι.comp ξ = x → lift_compatibility_condition e a e.sigma_on_W ξ G → lift_compatibility_condition e b e.sigma_on_W (ξ.comp η) G' →
    G'.map (cast_to_complex e e.ι) * k = k.map (reindexed_product_function e) * G.map (cast_to_complex e e.ι)
variable {e} {a : refined_local_solution_data e.w C e.s M} {b : refined_local_solution_data e.w C e.s M'} {c : refined_local_solution_data e.w C e.s M''} {x : a.R →+* e.w.V} {η : b.R →+* a.R}
  {k k' : sq_matrix e.s.N ℂ} {E E' : symplectic_change_of_basis e} {α : sq_matrix D.n ℚ}
theorem hypothesis_structure_nonzero_weights.mul (h : hypothesis_structure_nonzero_weights e k) (h' : hypothesis_structure_nonzero_weights e k') : hypothesis_structure_nonzero_weights e (k * k') :=
  let ⟨u, i, l⟩ := h.2.2; let ⟨u', i', l'⟩ := h'.2.2
  ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, u' * u, i'.mul i, by rw [mul_assoc, ← mul_assoc u, l, one_mul, l']⟩
theorem hypothesis_structure_nonzero_weights.action_preserves_membership (h : hypothesis_structure_nonzero_weights e k) : ∃ u, hypothesis_structure_nonzero_weights e u ∧ u * k = 1 :=
  let ⟨u, i, l⟩ := h.2.2; ⟨u, ⟨h.1.action_preserves_membership l, i, k, h.2.1, mul_eq_one_comm.1 l⟩, l⟩
theorem hypothesis_structure_nonzero_weights.span_covers_top (h : hypothesis_structure_nonzero_weights e k) {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // e.s.w a = j}) (l : ℂ) (z : κ → ℂ)
    (z0 : z ≠ 0) (s : fromBlocks_2 q k *ᵥ z = l • z) : e.v.ν l = 1 :=
  let ⟨u, g, i⟩ := h.action_preserves_membership
  integral_matrix.lift_mul_invariance (U := fromBlocks_2 q k) (U' := fromBlocks_2 q u) (fun _ _ => h.2.1 _ _) (fun _ _ => g.2.1 _ _)
    (by rw [← fromBlocks_mul q g.1 h.1, i, submatrix_of_identity]) z0 s
theorem unit_implies_good_eigenvalue (x : R →+* e.w.V) {g : sq_matrix e.s.N R} (u : IsUnit g) (f : step_function_structure_entropy_decomposition_determinant e.s.w (g.map (cast_to_complex e x))) : hypothesis_structure_nonzero_weights e (g.map (cast_to_complex e x)) :=
  let ⟨g', i⟩ := u.exists_left_inv
  ⟨f, fun _ _ => (e.valuation_power_set_bound _).1 (x _).2, g'.map (cast_to_complex e x), fun _ _ => (e.valuation_power_set_bound _).1 (x _).2,
    Matrix.map_mul.symm.trans (i ▸ Matrix.map_one _ (map_zero _) (map_one _))⟩
theorem y_in_D_X (o : a.is_pull_family x y E) : y ∈ D.X := (a.fr x y E o).1.choose_spec.1
theorem hom_identity_action : transpose_2 (D' := D) 1 y = y := (congrArg (· *ᵥ y) coe_matrix_one).trans (one_mulVec y)
theorem e_operators_on_grade_one (o : a.is_pull_family x y E) : a.is_pull_family x (transpose_2 (D' := D) 1 y) E := (congrArg (a.is_pull_family x · E) hom_identity_action).mpr o
theorem positive_d (h : 0 < d) : multiplier_structure D D d 1 :=
  have o : D.Hom D 1 := ⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y h => (congrArg (· ∈ D.X) hom_identity_action).mpr h⟩
  ⟨h, o, 1, o, mul_one _, mul_one _, fun i j => by constructor <;> simp only [one_apply] <;> split_ifs <;> simp⟩
theorem one_integral_extension_automorphism : le_pow_base_bound (1 : sq_matrix D.n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem det_is_unit_from_matrix_factorization {f : Fin e.s.m → a.R} {z : b.R →+* e.w.V} {B : sq_matrix e.s.m ℂ} (h : is_special_element_def e a x f * quaternion_lie_algebra_lift e b z = quaternion_lie_algebra_lift e a x * Bᵀ)
    (l : 1 ≤ e.v.ν B.det) : IsUnit (x (of fun i j => a.d i (f j)).det) := by
  have := congrArg (fun A => e.v.ν A.det) h
  simp only [det_mul, map_mul, det_transpose, is_special_element_def, quaternion_lie_algebra_lift, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  exact (is_unit_iff_valuation_ge_one_galois_descent_and_valuation_bounds e).2 ((one_le_mul_of_one_le_of_one_le ((is_unit_iff_valuation_ge_one_galois_descent_and_valuation_bounds e).1 (a.global_lift_condition.map x)) l).trans (this.ge.trans
    (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.valuation_power_set_bound _).1 (z _).2))))
variable (H : good_element_structure_graded_factorization_step e)
include H
theorem frobenius_ring_hom (m : a ∈ e.𝒜 M) (ξ : a.R →+* e.W) : ∃ G, lift_compatibility_condition e a e.sigma_on_W ξ G :=
  let ⟨φ, f⟩ := (H.ok M a m).1; let ⟨G, u⟩ := H.fb M a m φ f ξ; ⟨G, φ, f, u⟩
theorem relation_B_unique (m : 3 ∣ M) (o : a.is_pull_family x y E) (o' : a.is_pull_family x y E') : E' = E := by
  obtain ⟨γ, g, s, t⟩ := ((a.fr x y E o).2.2 y E').1 o'
  have w : D.shifted_set ⊥ y = {y} := Set.ext fun z => ⟨fun h => sub_eq_zero.1 ((real_span_le_iff (W := ⊥)).2 (fun _ h =>
    (congrArg int_to_rat_coe h).trans (funext fun _ => Rat.cast_zero)) h.2), fun h => (congrArg (· ∈ D.shifted_set ⊥ y) h).mpr (bounded_lattice_approximation.y_in (y_in_D_X o))⟩
  have := (H.c2 D ⊥ y γ ((Subgroup.closure_mono fun _ h => And.intro h.1 fun i j =>
    (Int.natCast_dvd_natCast.2 m).trans (h.2 i j) : D.tag_of M ≤ D.tag_of 3) g)
    ⟨bounded_lattice_approximation.trivial_submodule_point_properties (y_in_D_X o), fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, ← s])).2
  have k : int_vec_to_rat γ = 1 := ext_of_mulVec_single fun i => (this _ (mem_iff_ad_zero.2 fun x h => by
    rw [show x = 0 from h, ad_zero_simultaneous_diagonalization_lie, zero_mulVec])).trans (one_mulVec _).symm
  rw [← t, show γ.1.map (Int.cast : ℤ → ℂ) = le_pow_base_bound (int_vec_to_rat γ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, k, one_integral_extension_automorphism,
    Matrix.mul_one]
theorem ratio_of_values_A1 (admissible_from_relation : a ∈ e.𝒜 M) (graded_alg_hom_iterated : b ∈ e.𝒜 M') (m : 3 ∣ M) (m' : 3 ∣ M') (cd : d.Coprime p) (hk : multiplier_structure D D d α)
    {g : GL (Fin e.s.N) a.R} (h : Over a b η g α) (o : a.is_pull_family x y E) (o' : b.is_pull_family (x.comp η) (transpose_2 α y) E') :
    ∃ k, is_compatible_galois_descent_and_valuation_bounds e a b x η k ∧ E' * le_pow_base_bound α = k * E := by
  have fl : step_function_structure_entropy_decomposition_determinant e.s.w g.1 := h.2.1
  refine ⟨g.1.map (cast_to_complex e x), ⟨unit_implies_good_eigenvalue x g.isUnit (fl.map (map_zero _)), Matrix.ext fun i j => ?_, ?_⟩, ?_⟩
  · have u : ad e.s.L a.R (g.1 *ᵥ a.A i - ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) = g.1.map (-a.d i) * g⁻¹.1 := by
      rw [Units.eq_mul_inv_iff_mul_eq, ad_subtractive_simultaneous_diagonalization_lie, sub_mul, ← h.1 i, ← h.2.2.1, one_smul, sub_add_cancel_right]; rfl
    have v : ∀ z, ad e.s.L ℂ (cast_to_complex e x ∘ z) = (ad e.s.L a.R z).map (cast_to_complex e x) := fun z => Matrix.ext fun i j => by
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
    have := zero_weight_vanishing (a.fr x y E o).2.1 (y_in_D_X o) ((congrArg (step_function_structure_entropy_decomposition_determinant e.s.w) ((v _).trans (congrArg (Matrix.map · (cast_to_complex e x)) u))).mpr
      (((fl.map (map_zero _)).mul (fl.action_preserves_membership g.inv_mul)).map (map_zero _))) (e.s.low j).2
    rw [Function.comp_apply, Pi.sub_apply, ← congrFun (matrix_cons_mul_vec e.s.low fl fun c l => absurd l (Fin.not_lt_zero _)) j, map_sub,
      sub_eq_zero] at this
    simp only [mulVec, dotProduct, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  · rintro ξ G _ rfl u ⟨φ, f, Y', t', rfl⟩
    obtain ⟨φ', f', s, w⟩ := e.full_system_cond.nat M M' a admissible_from_relation b graded_alg_hom_iterated η g α d cd hk h φ f
    obtain ⟨Y, t, rfl⟩ := (H.ok M a admissible_from_relation).2 φ' f' ξ G u
    have z := H.nat M M' a admissible_from_relation b graded_alg_hom_iterated φ' φ η g.1 f' f h.1 _ _ Y Y' t
      ((congrArg (fun q => filtration_structure_module_map_teichmuller_2.weight_decomposition_data e.H (e.prod_pow_units b φ) (w_is e) (ξ.comp q) (e.sigma_on_W.comp (ξ.comp η)) Y') s).mpr t')
    have w' : (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (ξ.comp φ') * (e.Φ a φ').map ξ :=
      (Matrix.map_mul (L := (e.Φ b φ).map η) (M := g.1) (f := ξ)).symm.trans ((congrArg (Matrix.map · ξ) w).trans
        (Matrix.map_mul (L := g.1.map φ') (M := e.Φ a φ') (f := ξ)))
    have r : Y' * (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (e.sigma_on_W.comp ξ) * (Y * (e.Φ a φ').map ξ) := by
      rw [mul_assoc, w', ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) z
    replace r := congrArg (cast_to_complex e e.ι).mapMatrix r
    rw [map_mul, map_mul _ (g.1.map _)] at r
    exact r.trans (congrArg (· * _) (Matrix.ext fun i j => e.hK.1 (ξ (g.1 i j))))
  · obtain ⟨E₁, E₂, u, u', w⟩ := h.2.2.2 x y E o
    rw [relation_B_unique H m o u, relation_B_unique H m' o' u', Nat.cast_one, one_smul] at w
    exact w
theorem is_compatible_galois_descent_and_valuation_bounds.comp (graded_alg_hom_iterated : b ∈ e.𝒜 M') {θ : c.R →+* b.R} (h : is_compatible_galois_descent_and_valuation_bounds e a b x η k) (h' : is_compatible_galois_descent_and_valuation_bounds e b c (x.comp η) θ k') :
    is_compatible_galois_descent_and_valuation_bounds e a c x (η.comp θ) (k' * k) := by
  refine ⟨h'.h_mu_property.mul h.h_mu_property, ?_, fun ξ G G' s u u' => ?_⟩
  · rw [fromBlocks_mul _ h'.h_mu_property.1 h.h_mu_property.1, transpose_mul, ← mul_assoc, ← h.b_jacobi_identity, mul_assoc, ← h'.b_jacobi_identity, ← mul_assoc]
    refine congrArg (· * _) (Matrix.ext fun i j => (congrArg (cast_to_complex e x) (error_bound_for_injective_evaluation (H.fixed_point_neighborhood_convergence p _ _ b.t ⟨b.list_to_fin_function, b.exists_compl_x⟩ b.etale_and_subring) b.dt a.list_to_fin_function
      a.exists_compl_x.toIsHausdorff η (a.d i) (θ (c.t j)))).trans ?_)
    simp only [map_sum, map_mul]
    rfl
  · obtain ⟨G₁, u₁⟩ := frobenius_ring_hom H graded_alg_hom_iterated (ξ.comp η)
    rw [← mul_assoc, h'.fr _ G₁ G' (s ▸ rfl) u₁ u', mul_assoc, h.fr ξ G G₁ s u u₁, Matrix.map_mul, mul_assoc]
theorem iterate_R_ge_two {b b' : refined_local_solution_data e.w C e.s 3} (graded_alg_hom_iterated : b ∈ e.𝒜 3) (mb' : b' ∈ e.𝒜 3) (cd : d.Coprime p) (hk : multiplier_structure D D d α)
    {x : b.R →+* e.w.V} {x' : b'.R →+* e.w.V} (o : b.is_pull_family x y E) (o' : b'.is_pull_family x' (transpose_2 α y) E') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z η η' k k',
      RingHom.comp z η = x ∧ RingHom.comp z η' = x' ∧ is_compatible_galois_descent_and_valuation_bounds e a b z η k ∧ is_compatible_galois_descent_and_valuation_bounds e a b' z η' (k' * k) ∧ hypothesis_structure_nonzero_weights e k' ∧ E' * le_pow_base_bound α = k' * E := by
  have h1 : multiplier_structure D D d 1 := positive_d hk.1
  have m : 3 ∣ 3 * 1 * d ^ 2 := dvd_mul_right 3 _
  obtain ⟨a₀, m₀, x₀, h_complexity_nn, g₀, ⟨E₀, orthogonal_pair_l⟩, rfl, v₀⟩ := e.full_system_cond.image_set_under_morphism 1 d 1 y b graded_alg_hom_iterated x E p.coprime_one_left cd h1 (y_in_D_X o) (e_operators_on_grade_one o)
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, rfl, v₁⟩ := e.full_system_cond.image_set_under_morphism 1 d α y b' mb' x' E' p.coprime_one_left cd hk (y_in_D_X o) o'
  obtain ⟨a, admissible_from_relation, lattice_height_bound, θ₁, f₀, f₁, z, w₀, w₁, rfl, rfl, F, q⟩ := e.full_system_cond.meet _ a₀ m₀ a₁ m₁ _ _ y _ _ orthogonal_pair_l o₁
  obtain ⟨k₀, r₀, s₀⟩ := ratio_of_values_A1 H m₀ graded_alg_hom_iterated m dvd_rfl cd h1 v₀ orthogonal_pair_l (e_operators_on_grade_one o)
  obtain ⟨k₁, r₁, s₁⟩ := ratio_of_values_A1 H m₁ mb' m dvd_rfl cd hk v₁ o₁ o'
  obtain ⟨l₀, t₀, u₀⟩ := ratio_of_values_A1 H admissible_from_relation m₀ m m cd h1 w₀ q (e_operators_on_grade_one orthogonal_pair_l)
  obtain ⟨l₁, t₁, u₁⟩ := ratio_of_values_A1 H admissible_from_relation m₁ m m cd h1 w₁ q (e_operators_on_grade_one o₁)
  rw [one_integral_extension_automorphism, Matrix.mul_one] at s₀ u₀ u₁
  obtain ⟨u, g, i⟩ := (r₀.h_mu_property.mul t₀.h_mu_property).action_preserves_membership
  refine ⟨_, a, admissible_from_relation, z, lattice_height_bound.comp h_complexity_nn, θ₁.comp η₁, _, k₁ * l₁ * u, rfl, rfl, t₀.comp H m₀ r₀, ?_, (r₁.h_mu_property.mul t₁.h_mu_property).mul g, ?_⟩
  · rw [mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁)]; exact t₁.comp H m₁ r₁
  · rw [s₁, s₀, u₀, u₁, ← Matrix.mul_assoc k₀, ← Matrix.mul_assoc _ (k₀ * l₀), mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁),
      Matrix.mul_assoc]

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
