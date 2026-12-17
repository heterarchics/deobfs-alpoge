import Proofs.galois_integral_extension
import Proofs.integral_closure_localization
import Proofs.etale_localization_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.eigenvalue_bound_set
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism IsLocalRing
open Subring (inclusion)
open evaluation_subspace (matroid_isomorphism differential_matrix_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} {p : ℕ} [hp : Fact p.Prime] {v : transcendental_witness p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.quaternion_structure v M R} {δ' : W.quaternion_structure v M' R'} {a : refined_local_solution_data v C s M} {b : refined_local_solution_data v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : vec_2 D.n ℝ} {α : sq_matrix D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem lift_zero_mem (h : compatibility_condition_extension_data_boundedness a δ ι) : a ∈ W.is_compatible_with_data v M := ⟨R, _, δ, ι, h⟩
theorem relation_forward_direction (h : compatibility_condition_extension_data_boundedness a δ ι) {x} (t : a.is_pull_family x y E) : δ.shift_le_x (x.comp ι) y := ((h.on _ _ _).1 t).1
theorem approximation_lift_existence (h : compatibility_condition_extension_data_boundedness a δ ι) {x : a.R →+* v.V} (t : δ.shift_le_x (x.comp ι) y) : ∃ E, a.is_pull_family x y E := ⟨_, (h.on _ _ _).2 ⟨t, rfl⟩⟩
theorem lift (exists_compl_x : p_adic_completion_uniqueness) (h : compatibility_condition_extension_data_boundedness a δ ι) {T : Type} [CommRing T] (c : main_structure_valuation_subgroup_factorization p T) (f : R →+* T) : ∃! f' : a.R →+* T, f'.comp ι = f :=
  ((exists_compl_x p _ R _ hp.out δ.to_onnf_abbrev).2 _ ι h.cp).2.2.2.2.1 T f c
theorem relation_B_unique (exists_compl_x : p_adic_completion_uniqueness) (h : compatibility_condition_extension_data_boundedness a δ ι) {T : Type} [CommRing T] (c : main_structure_valuation_subgroup_factorization p T) {f f' : a.R →+* T} (e : f.comp ι = f'.comp ι) : f = f' :=
  (lift exists_compl_x h c _).unique e rfl
theorem on (exists_compl_x : p_adic_completion_uniqueness) (P : W.valuation_subring_properties N v) (h : compatibility_condition_extension_data_boundedness a δ ι) {x₀} (t : δ.shift_le_x x₀ y) : ∃ x, x.comp ι = x₀ ∧ ∃ E, a.is_pull_family x y E := by
  obtain ⟨x, rfl, -⟩ := lift exists_compl_x h P.pr.2.2.1 x₀
  exact ⟨x, rfl, approximation_lift_existence h t⟩
omit hp in
def push (δ : W.quaternion_structure v M R) (η : R →+* R') (to_onnf_abbrev : fast_growing_structure p (η ∘ δ.φ ∘ (W.P δ.j).t)) (x : R' →+* v.V) (t : δ.shift_le_x (x.comp η) y) : W.quaternion_structure v M R' :=
  ⟨δ.j, δ.S, δ.left_right_mul, δ.distance_bound_for_approximants_probabilistic_independence_bounds, η.comp δ.lam, δ.g.map η, to_onnf_abbrev, evaluation_subspace.preserved_under_ring_hom_composition_frame_derivation_lift_3 δ.iso η, x, y, t⟩
omit hp in
theorem subring_transitivity_via_center {O} {S T : Subring W.F} (o : W.growth_bound_structure O M i S) (z : W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z O i) ≤ T) (l : S ≤ W.integral_closure_subring_valuation_subring_equivalence_2 T) : S ≤ T := by
  obtain ⟨-, -, k, -, kappa_injective, inverse_mul_self_eq_one_conjugate_transpose_eigenvalue, op⟩ := o
  obtain ⟨n, u⟩ := op 1 (one_mem _)
  have := inverse_relation_from_unit (z (IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)))
    (integral_closure_monotone_valuation_subring_equivalence (sup_le l ((le_sup_left.trans (subset_integral_closure.trans z)).trans subset_integral_closure)) inverse_mul_self_eq_one_conjugate_transpose_eigenvalue)
  exact fun a m => (op a m).elim fun _ u => cancel_power_in_subring kappa_injective this (z u)
omit hp in
theorem ring_hom_image_in_subring_valuation_etale_compatibility {S : Subring W.F} {ε : S →+* v.V} (t : W.triplet_structure y (orbit_embedding v ε)) : S ≤ W.NonnegMulHom y v.V.toSubring := fun a m =>
  (mem_integral_closure_subring_iff t.lift_zero_mem).2 ⟨_, (ε _).2, t ⟨a, m⟩⟩
omit hp in
theorem lifted_char_poly_eval (lift_zeros_mod_nilpotent : etale_valuation_lifting) {𝒢} (ok : W.is_complete_family N 𝒢) (ε : W.S j →+* v.V) : ∃ (R : Type) (_ : CommRing R) (φ : W.S j →+* R) (g : sq_matrix s.N R)
    (x : R →+* v.V), φ.Etale ∧ matroid_isomorphism (W.P j) W.𝒬 φ g ∧ x.comp φ = ε := by
  haveI := residue_field_alg_closed_valuation_etale_compatibility v.V
  obtain ⟨a, -, φ, g, z, h, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
  obtain ⟨x, u, -⟩ := (lift_zeros_mod_nilpotent _ _ φ h.etale_and_subring.1).1 v.V ε z e
  exact ⟨_, _, φ, g, x, h.etale_and_subring.1, h.etale_and_subring.2, u.1⟩
theorem distance_bound_for_approximants_probabilistic_independence_bounds (P : W.valuation_subring_properties N v) (c : M.Coprime p) : chain_threshold_structure (3 * M) ∧ (3 * M).Coprime p :=
  ⟨⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => hp.out.ne_one (by simpa [e] using c)), dvd_mul_right _ _⟩,
    .mul_left ((hp.out.coprime_iff_not_dvd.2 fun u => P.pr.2.1 (u.mul_right N)).symm) c⟩
variable (A : W.main_axioms_valuation_subring_equivalence H N)
include A
omit hp
theorem field_subring_le_image (m : y ∈ D.X) {O} : ring_hom_agreement_on_vanishing_elements W.F O ≤ W.NonnegMulHom y O := integral_closure_le_of_mem fun c u => (mem_integral_closure_subring_iff m).2 ⟨_, u, A.equiv_algebraMap m c⟩
theorem center_le_image_subring (c : matrix_inverse_data v C i y) : W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z v.V.toSubring i) ≤ W.NonnegMulHom y v.V.toSubring := fun a m =>
  have e := rel_exists_ev c.1 ⟨a, ((A.reg y c.1 i).1 c.2.1).2 (integral_closure_monotone_of_subset (Z_O_i_monotone le_top) m)⟩
  (mem_integral_closure_subring_iff c.1).2 ⟨_, e.int (fun _ u => (mem_integral_closure_subring_iff c.1).1 (Z_O_i_le_S (field_subring_le_image A c.1) (fun l => (mem_integral_closure_subring_iff c.1).2 ⟨_, c.2.2.1 l, A.theta_ratio_membership c.1 c.2.1 l⟩) u)) m, e⟩
theorem phi_is_etale_valuation_etale_compatibility (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (δ : W.quaternion_structure v M R) : δ.φ.Etale := ((etale_eval2_hom_property _ _ _ (A.etale_and_subring δ.j).1).2.2.2.1 R δ.φ).1.1 δ.to_onnf_abbrev.1
theorem lam_is_etale (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (δ : W.quaternion_structure v M R) : δ.lam.Etale :=
  ((etale_eval2_hom_property _ _ _ (((etale_eval2_hom_property _ _ _ (A.etale_and_subring δ.j).1).2.2.2.1 _ _).1.2 δ.left_right_mul.etale_and_subring)).2.2.2.1 R δ.lam).1.1 δ.to_onnf_abbrev.1
theorem eval_formula_theta {ε : W.S j →+* ℂ} (t : W.triplet_structure y ε) {l} {c : W.S j} (e : c.1 = W.f (W.i j) l) : ε c = C.θ 3 y l / C.θ 3 y (W.i j) :=
  (t c).is_lift_unique (e ▸ A.theta_ratio_membership t.lift_zero_mem (A.theta_nonzero_divisibility_equivariance t.lift_zero_mem t.le) l)
theorem subring_triviality (T : Subring (W.S j)) (k : ∀ a, ⟨_, A.kappa_in_S_j a⟩ ∈ T) (f : ∀ l, ⟨_, A.f_in_S_j l⟩ ∈ T)
    (u : ∀ a ∈ T, ∀ b, a * b = 1 → a = N ∨ a = ⟨_, A.h_in_S_j j⟩ → b ∈ T) (a : W.S j) : a ∈ T := by
  have k' : ∀ a, W.κ a ∈ T.map (W.S j).subtype := fun a => ⟨_, k a, rfl⟩
  have f' : ∀ l, W.f (W.i j) l ∈ T.map (W.S j).subtype := fun l => ⟨_, f l, rfl⟩
  obtain ⟨c, m, e⟩ := eval2_mv_poly_in_S k' f' (W.U j)
  obtain rfl : c = ⟨_, A.h_in_S_j j⟩ := Subtype.ext e
  obtain ⟨c, m, e⟩ := A.s_le_t_pow.2 ⟨⟨k', f'⟩, ⟨⟨_, (A.s_le_t_pow.1 le_rfl).2.1⟩, u N (natCast_mem _ _) _
    (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (.inl rfl), rfl⟩, ⟨_, (A.s_le_t_pow.1 le_rfl).2.2⟩,
    u _ m _ (Subtype.ext (mul_inv_cancel₀ (A.gen j).2.1)) (.inr rfl), rfl⟩ a.2
  exact Subtype.ext e ▸ m
variable (P : W.valuation_subring_properties N v)
include P
theorem val_D_L (c : 𝓞 K) : ∃ z : ℤ, ∀ y (w : v.V), W.set_indicator_representation y (W.κ c) w → (p : v.V) ∣ w - z := by
  by_cases m : ((c : K) : ℂ) ∈ v.V
  · obtain ⟨z, u⟩ := P.pr.2.2.2 _ (c : K).2 m
    exact ⟨z, fun y w e => ⟨⟨_, u⟩, Subtype.ext ((congrArg (· - (z : ℂ)) (e.is_lift_unique (A.relation_kappa_a e.1 c))).trans
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)).symm)⟩⟩
  · exact ⟨0, fun y w e => (m (e.is_lift_unique (A.relation_kappa_a e.1 c) ▸ w.2)).elim⟩
include hp
theorem mk (exists_compl_x : p_adic_completion_uniqueness) (is_adic_complete_of_two_conditions : isomorphism_extension_property_integral_extension_automorphism) (δ : W.quaternion_structure v M R) : ∃ a ι, compatibility_condition_extension_data_boundedness a δ ι := by
  obtain ⟨Q, _, ι, c⟩ := (exists_compl_x p _ R _ hp.out δ.to_onnf_abbrev).1
  obtain ⟨a, e, h⟩ := is_adic_complete_of_two_conditions _ _ _ _ W _ H _ A p v P M R δ Q ι c
  exact ⟨a, _, h⟩
theorem compatibility_uniqueness (exists_compl_x : p_adic_completion_uniqueness) (extend_by_default : uniqueness_compatibility_property) (h : compatibility_condition_extension_data_boundedness a δ ι) (h' : compatibility_condition_extension_data_boundedness b δ' ι') {h_complexity_nn} (m : δ.equivalence_conditions δ' α h_complexity_nn) {x : a.R →+* v.V} {x' : b.R →+* v.V}
    (e : (x.comp ι).comp h_complexity_nn = x'.comp ι') : ∃ η c, x.comp η = x' ∧ Over a b η c α := by
  obtain ⟨⟨η, u, -⟩, k⟩ := extend_by_default _ _ _ _ W _ H _ A p v P M R δ a ι h M' R' δ' b ι' h_complexity_nn h'
  obtain ⟨c, o⟩ := (k η u).1 α m
  exact ⟨η, c, relation_B_unique exists_compl_x h' P.pr.2.2.1 (by rw [RingHom.comp_assoc, u]; exact e), o⟩
theorem joint_condition_transfer (extend_by_default : uniqueness_compatibility_property) (h : compatibility_condition_extension_data_boundedness a δ ι) (h' : compatibility_condition_extension_data_boundedness b δ' ι') {h_complexity_nn} (m : δ.theta_function_properties_trace_identities_and_valuation_bounds δ' h_complexity_nn) (k : ∀ x y, δ.shift_le_x x y → δ'.shift_le_x (x.comp h_complexity_nn) y)
    {η : b.R →+* a.R} (e : η.comp ι' = ι.comp h_complexity_nn) : bool_eq a b η :=
  ((extend_by_default _ _ _ _ W _ H _ A p v P M R δ a ι h M' R' δ' b ι' h_complexity_nn h').2 η e).2 m k

end almost_complex_lattice_automorphic.integral_extension_automorphism.eigenvalue_bound_set
