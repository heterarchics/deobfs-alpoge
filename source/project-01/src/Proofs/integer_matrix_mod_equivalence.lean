import Proofs.lie_module_prime_filter

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace poly_q

def decode_index (N : ℕ) : real_matrix g ℤ →+* real_matrix g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem equiv_mod_iff_map_eq {N : ℕ} {A B : real_matrix g ℤ} : approx_mod_integer N A B ↔ decode_index N A = decode_index N B := by
  constructor
  · intro h; ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).2 this).symm
  · intro h i j
    rw [Matrix.sub_apply]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).1 (congrFun (congrFun h i) j).symm

theorem mod_equiv_refl (N : ℕ) (A : real_matrix g ℤ) : approx_mod_integer N A A := equiv_mod_iff_map_eq.2 rfl
theorem mod_equiv_symm {N : ℕ} {A B : real_matrix g ℤ} (h : approx_mod_integer N A B) : approx_mod_integer N B A := equiv_mod_iff_map_eq.2 (equiv_mod_iff_map_eq.1 h).symm
theorem mod_equiv_trans {N : ℕ} {A B C : real_matrix g ℤ} (h : approx_mod_integer N A B) (h' : approx_mod_integer N B C) : approx_mod_integer N A C :=
  equiv_mod_iff_map_eq.2 ((equiv_mod_iff_map_eq.1 h).trans (equiv_mod_iff_map_eq.1 h'))
theorem rel_dvd_of_dvd {N N' : ℕ} {A B : real_matrix g ℤ} (d : N ∣ N') (h : approx_mod_integer N' A B) : approx_mod_integer N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem equiv_conj_mul {N : ℕ} {A B C D : real_matrix g ℤ} (h : approx_mod_integer N A B) (h' : approx_mod_integer N C D) : approx_mod_integer N (A * C) (B * D) := by
  rw [equiv_mod_iff_map_eq] at *; rw [map_mul, map_mul, h, h']

theorem int_to_rat_mul (A B : real_matrix g ℤ) : int_to_rat_matrix (A * B) = int_to_rat_matrix A * int_to_rat_matrix B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem ring_hom_one_matrix_quadratic_form_bounds_2 : int_to_rat_matrix (1 : real_matrix g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem norm_neg_lie_ideal_classification_and_cocycle (A : real_matrix g ℤ) : int_to_rat_matrix (-A) = -int_to_rat_matrix A := by ext i j; simp [int_to_rat_matrix]
theorem unit_mul_inv (γ : multiplicative_submultiplicative g) : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
theorem unit_inv_mul (γ : multiplicative_submultiplicative g) : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
theorem norm_inv_unit (γ : multiplicative_submultiplicative g) : (int_to_rat_matrix γ.1)⁻¹ = int_to_rat_matrix (γ⁻¹).1 :=
  Matrix.inv_eq_right_inv (by rw [← int_to_rat_mul, unit_mul_inv, ring_hom_one_matrix_quadratic_form_bounds_2])

section
variable (h2 : inductive_hypothesis)
include h2
theorem action_via_norm (γ : real_matrix g ℤ) : H_det_one γ = mobius_transform_matrix_quadratic_form_bounds (int_to_rat_matrix γ) := funext fun τ => (h2 g).1 γ τ
theorem action_closure (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : H_det_one γ.1 τ ∈ symm_implies g := by
  rw [action_via_norm h2]; exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1
theorem action_mul (δ γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : H_det_one (δ * γ).1 τ = H_det_one δ.1 (H_det_one γ.1 τ) := by
  simp only [action_via_norm h2]
  have : int_to_rat_matrix (δ * γ).1 = int_to_rat_matrix δ.1 * int_to_rat_matrix γ.1 := int_to_rat_mul _ _
  rw [this]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.2 _ ((h2 g).2.1 δ).1
theorem mulVec_one_x (τ : valuation_ring_structure g) : H_det_one (1 : multiplicative_submultiplicative g).1 τ = τ := by
  rw [action_via_norm h2]
  have : int_to_rat_matrix (1 : multiplicative_submultiplicative g).1 = 1 := ring_hom_one_matrix_quadratic_form_bounds_2
  rw [this]; exact ((h2 g).2.2.1 τ).1
theorem action_inv_left (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : H_det_one (γ⁻¹).1 (H_det_one γ.1 τ) = τ := by
  rw [← action_mul h2 _ _ h, inv_mul_cancel, mulVec_one_x h2]
theorem action_inv_right (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : H_det_one γ.1 (H_det_one (γ⁻¹).1 τ) = τ := by
  rw [← action_mul h2 _ _ h, mul_inv_cancel, mulVec_one_x h2]
theorem exists_unit_norm_one_equiv_action {K : ℕ} (ε : multiplicative_submultiplicative g) (h : approx_mod_integer K ε.1 1 ∨ approx_mod_integer K ε.1 (-1)) :
    ∃ ε' : multiplicative_submultiplicative g, approx_mod_integer K ε'.1 1 ∧ ∀ τ ∈ symm_implies g, H_det_one ε'.1 τ = H_det_one ε.1 τ := by
  rcases h with h | h
  · exact ⟨ε, h, fun _ _ => rfl⟩
  · let m : multiplicative_submultiplicative g := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
    refine ⟨m * ε, ?_, fun τ hτ => ?_⟩
    · have := equiv_conj_mul (mod_equiv_refl K (-1 : real_matrix g ℤ)) h
      rw [neg_mul_neg, one_mul] at this
      exact this
    · rw [action_mul h2 _ _ hτ, action_via_norm h2 m.1]
      have : int_to_rat_matrix m.1 = -1 := by rw [← ring_hom_one_matrix_quadratic_form_bounds_2, ← norm_neg_lie_ideal_classification_and_cocycle]
      rw [this]; exact ((h2 g).2.2.1 _).2
theorem minor_of_product (δ γ : multiplicative_submultiplicative g) {X : Set (valuation_ring_structure g)} (h : X ⊆ symm_implies g) :
    H_det_one (δ * γ).1 '' X = H_det_one δ.1 '' (H_det_one γ.1 '' X) := by
  rw [Set.image_image]; exact Set.image_congr fun τ hτ => action_mul h2 _ _ (h hτ)
theorem action_image_one (X : Set (valuation_ring_structure g)) : H_det_one (1 : multiplicative_submultiplicative g).1 '' X = X := by
  rw [Set.image_congr fun τ _ => mulVec_one_x h2 τ, Set.image_id']
theorem image_of_subset_stays_in_domain (γ : multiplicative_submultiplicative g) {X : Set (valuation_ring_structure g)} (h : X ⊆ symm_implies g) : H_det_one γ.1 '' X ⊆ symm_implies g := by
  rintro _ ⟨τ, hτ, rfl⟩; exact action_closure h2 γ (h hτ)
theorem inverse_action_recovers_preimage {γ : multiplicative_submultiplicative g} {X Y : Set (valuation_ring_structure g)} (h : X ⊆ symm_implies g) (e : H_det_one γ.1 '' X = Y) :
    H_det_one (γ⁻¹).1 '' Y = X := by
  rw [← e, ← minor_of_product h2 _ _ h, inv_mul_cancel, action_image_one h2]
theorem subset_of_saturation (Γ : Subgroup (multiplicative_submultiplicative g)) (X : Set (valuation_ring_structure g)) : X ⊆ orbit_action Γ X :=
  fun τ h => ⟨1, Γ.one_mem, τ, h, (mulVec_one_x h2 τ).symm⟩
theorem saturation_invariant_under_group_action {Γ : Subgroup (multiplicative_submultiplicative g)} {γ : multiplicative_submultiplicative g} (hγ : γ ∈ Γ) {X : Set (valuation_ring_structure g)} (h : X ⊆ symm_implies g) :
    orbit_action Γ (H_det_one γ.1 '' X) = orbit_action Γ X := by
  ext τ; constructor
  · rintro ⟨δ, hδ, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨δ * γ, Γ.mul_mem hδ hγ, y, hy, (action_mul h2 _ _ (h hy)).symm⟩
  · rintro ⟨δ, hδ, y, hy, rfl⟩
    refine ⟨δ * γ⁻¹, Γ.mul_mem hδ (Γ.inv_mem hγ), _, ⟨y, hy, rfl⟩, ?_⟩
    rw [← action_mul h2 _ _ (h hy), inv_mul_cancel_right]
theorem finite_index_finite_orbits (Γ : Subgroup (multiplicative_submultiplicative g)) (hΓ : Γ.FiniteIndex) {X : Set (valuation_ring_structure g)} (h : X ⊆ symm_implies g) :
    {Z | ∃ γ : multiplicative_submultiplicative g, Z = orbit_action Γ (H_det_one γ.1 '' X)}.Finite := by
  refine (Set.finite_range fun q : multiplicative_submultiplicative g ⧸ Γ => orbit_action Γ (H_det_one (q.out⁻¹).1 '' X)).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul Γ γ⁻¹
  refine ⟨QuotientGroup.mk γ⁻¹, ?_⟩
  simp only [hδ, _root_.mul_inv_rev, inv_inv]
  rw [minor_of_product h2 _ _ h, saturation_invariant_under_group_action h2 (Γ.inv_mem δ.2) (image_of_subset_stays_in_domain h2 γ h)]
theorem move (h12 : axiom_equivariance) (γ : multiplicative_submultiplicative g) (𝔩 : Lie g) : ∃ coset_elem : Lie g, galois_descent_data_galois_descent_framework (int_to_rat_matrix γ.1) 𝔩 coset_elem ∧
    Module.finrank ℚ coset_elem = Module.finrank ℚ 𝔩 ∧ ∀ τ ∈ symm_implies g, (compatible_tau_lie 𝔩 τ → compatible_tau_lie coset_elem (H_det_one γ.1 τ)) ∧
      (stewart_theorem_identity 𝔩 τ → stewart_theorem_identity coset_elem (H_det_one γ.1 τ)) ∧ H_det_one γ.1 '' shifted_set 𝔩 τ = shifted_set coset_elem (H_det_one γ.1 τ) ∧
      ex_mem_degree_sum coset_elem (H_det_one γ.1 τ) = ex_mem_degree_sum 𝔩 τ := by
  obtain ⟨a, -, c⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨coset_elem, h⟩ := a 𝔩
  obtain ⟨c1, -, matrix_divisibility_implies_subspace_preservation⟩ := c 𝔩 coset_elem h
  refine ⟨coset_elem, h, c1, fun τ hτ => ?_⟩
  rw [action_via_norm h2]
  exact ⟨(matrix_divisibility_implies_subspace_preservation τ hτ).1, (matrix_divisibility_implies_subspace_preservation τ hτ).2.1, (matrix_divisibility_implies_subspace_preservation τ hτ).2.2.2⟩
end

theorem saturation_monotone (Γ : Subgroup (multiplicative_submultiplicative g)) {X Y : Set (valuation_ring_structure g)} (h : X ⊆ Y) : orbit_action Γ X ⊆ orbit_action Γ Y := by
  rintro _ ⟨γ, hγ, y, hy, rfl⟩; exact ⟨γ, hγ, y, h hy, rfl⟩
theorem cone_in_domain (𝔩 : Lie g) (τ : valuation_ring_structure g) : shifted_set 𝔩 τ ⊆ symm_implies g := fun _ h => h.1

theorem convergence_right_translation (h4 : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) {ρ : ℂ ≃+* ℂ} {a b : valuation_ring_structure g} {u : ℕ → real_matrix g ℤ} (m : is_Galois_equivariant_pair ρ a b u) (δ : multiplicative_submultiplicative g)
    (h : approx_mod_integer 4 δ.1 1 ∨ approx_mod_integer 4 δ.1 (-1)) : is_Galois_equivariant_pair ρ a (H_det_one δ.1 b) fun N => δ.1 * u N :=
  (h4 g).1 ρ (RingEquiv.refl ℂ) a b _ u _ m ((h4 g).2 δ b m.tgt h)
theorem convergence_left_translation (h4 : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) {ρ : ℂ ≃+* ℂ} {a b : valuation_ring_structure g} {u : ℕ → real_matrix g ℤ} (ha : a ∈ symm_implies g) (δ : multiplicative_submultiplicative g)
    (h : approx_mod_integer 4 δ.1 1 ∨ approx_mod_integer 4 δ.1 (-1)) (m : is_Galois_equivariant_pair ρ (H_det_one δ.1 a) b u) : is_Galois_equivariant_pair ρ a b fun N => u N * δ.1 :=
  (h4 g).1 (RingEquiv.refl ℂ) ρ a _ b _ u ((h4 g).2 δ a ha h) m
theorem divisor_convergence_inheritance {ρ : ℂ ≃+* ℂ} {a b x y : valuation_ring_structure g} {u : ℕ → real_matrix g ℤ} (m : is_Galois_equivariant_pair ρ a b u) {N N' : ℕ} (h0 : 0 < N')
    (d : N ∣ N') (h : transfer_relation_at_N ρ u N' x y) : transfer_relation_at_N ρ u N x y := by
  obtain ⟨v, mv, c⟩ := h
  exact ⟨v, mv, mod_equiv_trans (mv.zmod_cast_compatibility N N' h0 d) (mod_equiv_trans (rel_dvd_of_dvd d c) (mod_equiv_symm (m.zmod_cast_compatibility N N' h0 d)))⟩
theorem convergence_at_all_levels {ρ : ℂ ≃+* ℂ} {a b : valuation_ring_structure g} {u : ℕ → real_matrix g ℤ} (m : is_Galois_equivariant_pair ρ a b u) (N : ℕ) : transfer_relation_at_N ρ u N a b :=
  ⟨u, m, mod_equiv_refl _ _⟩

theorem congruence_mod_2M {M : ℕ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} (l : filtration_pair g M 𝒯) {γ : multiplicative_submultiplicative g} (h : γ ∈ stab_u g M) :
    approx_mod_integer (2 * M) γ.1 1 ∨ approx_mod_integer (2 * M) γ.1 (-1) := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, b⟩ := l
  exact b.poly_congruent_mod_uniformizer_implies_divisibility γ h
theorem congruence_mod_4 {M : ℕ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} (l : filtration_pair g M 𝒯) {γ : multiplicative_submultiplicative g} (h : γ ∈ stab_u g M) :
    approx_mod_integer 4 γ.1 1 ∨ approx_mod_integer 4 γ.1 (-1) :=
  (congruence_mod_2M l h).imp (rel_dvd_of_dvd (l.2.1.mul_left 2)) (rel_dvd_of_dvd (l.2.1.mul_left 2))

theorem integer_weight_existence {α : Type} {𝒳 : Set α} (f : 𝒳.Finite) (P : α → ℕ → Prop)
    (hP : ∀ Y n n', 0 < n' → n ∣ n' → P Y n' → P Y n) (h : ∀ n, 0 < n → ∃ Y ∈ 𝒳, P Y n) :
    ∃ Y ∈ 𝒳, ∀ n, 0 < n → P Y n := by
  by_contra hc
  have : ∀ Y, ∃ n, 0 < n ∧ (Y ∈ 𝒳 → ¬ P Y n) := fun Y => by
    by_contra h'
    push Not at h'
    exact hc ⟨Y, (h' 1 one_pos).1, fun n hn => (h' n hn).2⟩
  choose n hn using this
  have hp : 0 < ∏ Y ∈ f.toFinset, n Y := Finset.prod_pos fun Y _ => (hn Y).1
  obtain ⟨Y, hY, h_diag⟩ := h _ hp
  exact (hn Y).2 hY (hP Y _ _ hp (Finset.dvd_prod_of_mem n (f.mem_toFinset.2 hY)) h_diag)

theorem valuation_subring_span_inequality (M : ℕ) : (fun _ => 1 : valuation_ring_structure g → ℂ) ∈ unrestricted_homogeneous_eval_set M :=
  ⟨0, 1, isHomogeneous_one _ _, fun _ => trivial, by simp⟩
theorem product_of_modular_forms_is_modular_form {M : ℕ} {f f' : valuation_ring_structure g → ℂ} (h : f ∈ unrestricted_homogeneous_eval_set M) (h' : f' ∈ unrestricted_homogeneous_eval_set M) :
    (fun τ => f τ * f' τ) ∈ unrestricted_homogeneous_eval_set M := by
  obtain ⟨k, P, hP, -, rfl⟩ := h
  obtain ⟨k', P', hP', -, rfl⟩ := h'
  exact ⟨k + k', P * P', hP.mul hP', fun _ => trivial, by simp⟩
theorem zero_set_is_constructible {𝓕 : Set (valuation_ring_structure g → ℂ)} {f : valuation_ring_structure g → ℂ} (h : f ∈ 𝓕) : ring_like_structure_on_relation 𝓕 {τ ∈ symm_implies g | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem vanishing_locus_subset_upper_half_plane {𝓕 : Set (valuation_ring_structure g → ℂ)} {W : Set (valuation_ring_structure g)} (h : ring_like_structure_on_relation 𝓕 W) : W ⊆ symm_implies g := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1

theorem finite_cover_integral_domain_lemma {M : ℕ} {B : Set (valuation_ring_structure g)} (hB : B ⊆ symm_implies g) (ne : B.Nonempty)
    (join_adjoin_refinement : ∀ f ∈ unrestricted_homogeneous_eval_set M, ∀ f' ∈ unrestricted_homogeneous_eval_set M, (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) {𝒞 : Set (Set (valuation_ring_structure g))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) Y) (val_compatibility : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra hc
  have hc' : ∀ Y ∈ 𝒞, ¬ B ⊆ Y := fun Y hY h => hc ⟨Y, hY, h⟩
  have key : ∃ f ∈ unrestricted_homogeneous_eval_set M, (∀ Y ∈ 𝒞, ∀ τ ∈ Y, f τ = 0) ∧ ¬ ∀ τ ∈ B, f τ = 0 := by
    clear val_compatibility hc
    induction 𝒞, fin using Set.Finite.induction_on with
    | empty => exact ⟨_, valuation_subring_span_inequality M, by simp, fun h => one_ne_zero (h _ ne.some_mem)⟩
    | @insert Y s _ _ ih =>
      obtain ⟨f, hf, pair_zero_eq_eq, f1⟩ := ih (fun Z morphism_evaluation_at_points => cl Z (Set.mem_insert_of_mem _ morphism_evaluation_at_points))
        (fun Z morphism_evaluation_at_points => hc' Z (Set.mem_insert_of_mem _ morphism_evaluation_at_points))
      obtain ⟨T, hT, e⟩ := cl Y (Set.mem_insert _ _)
      have : ∃ f' ∈ T, ¬ ∀ τ ∈ B, f' τ = 0 := by
        by_contra h
        push Not at h
        exact hc' Y (Set.mem_insert _ _) fun τ hτ => e ▸ ⟨hB hτ, fun f' hf' => h f' hf' τ hτ⟩
      obtain ⟨f', hf', f2⟩ := this
      refine ⟨_, product_of_modular_forms_is_modular_form hf (hT hf'), ?_, fun h => (join_adjoin_refinement f hf f' (hT hf') h).elim f1 f2⟩
      rintro Z (rfl | morphism_evaluation_at_points) τ hτ
      · rw [e] at hτ; simp [hτ.2 f' hf']
      · simp [pair_zero_eq_eq Z morphism_evaluation_at_points τ hτ]
  obtain ⟨f, -, pair_zero_eq_eq, f1⟩ := key
  exact f1 fun τ hτ => let ⟨Y, hY, h⟩ := val_compatibility hτ; pair_zero_eq_eq Y hY τ h

end poly_q
end matrix_quadratic_form_bounds
