import Mathlib
import Proofs.irreducible_component_dimension
set_option autoImplicit false

noncomputable section

namespace matrix_quadratic_form_bounds.F

open MvPolynomial

private theorem eval_homogeneous_scalar_mul_gaussian_theta_transformations {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = k := by
    rw [← hP (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    total_coeff_degree]
  ring

private theorem frac_ring_poly_relation_symmetric_irreducible_component_dimension_3 {κ : Type} {x y : κ → ℂ} (h : sieve_parameter_conditions x y) : sieve_parameter_conditions y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem frac_ring_poly_relation_transitive_irreducible_component_dimension_3 {κ : Type} {x y z : κ → ℂ} (h : sieve_parameter_conditions x y) (h' : sieve_parameter_conditions y z) : sieve_parameter_conditions x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem zero_set_respects_relation {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {K : Set ℂ}
    {f : A → ℂ} (hf : f ∈ homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) {a b : A} (h : sieve_parameter_conditions (θ a) (θ b)) : f a = 0 ↔ f b = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, hab⟩ := h
  show eval (θ a) P = 0 ↔ eval (θ b) P = 0
  rw [hab, eval_homogeneous_scalar_mul_gaussian_theta_transformations hP]
  simp [hs]

private theorem membership_respects_relation {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {K : Set ℂ} {V : Set A} (hV : ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V) {a b : A} (ha : a ∈ X) (hb : b ∈ X)
    (h : sieve_parameter_conditions (θ a) (θ b)) : a ∈ V ↔ b ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact and_congr (iff_of_true ha hb) (forall₂_congr fun f hf => zero_set_respects_relation (hT hf) h)

private theorem eval_map_ring_equiv_zero {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {p p' : A} (h : frobenius_data_unitary_approximation_setup X θ σ p p') {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) : eval (θ p') (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  obtain ⟨-, -, s, hs, hθ⟩ := h
  have hσ : eval (fun i => σ (θ p i)) (map σ.toRingHom P) = σ (eval (θ p) P) :=
    (map_eval σ.toRingHom (θ p) P).symm
  rw [hθ, eval_homogeneous_scalar_mul_gaussian_theta_transformations (hP.map _), hσ]
  simp [hs]

private theorem map_ring_equiv_inverse_cancel (σ : ℂ ≃+* ℂ) {κ : Type} (P : MvPolynomial κ ℂ) :
    map σ.toRingHom (map σ.symm.toRingHom P) = P := by
  ext m
  simp [coeff_map]

private theorem galois_relation_symmetric {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ}
    {a b : A} (h : frobenius_data_unitary_approximation_setup X θ σ.symm a b) : frobenius_data_unitary_approximation_setup X θ σ b a := by
  obtain ⟨ha, hb, s, hs, hθ⟩ := h
  have bounded_dependence_5 : σ s ≠ 0 := (map_ne_zero σ).mpr hs
  refine ⟨hb, ha, (σ s)⁻¹, inv_ne_zero bounded_dependence_5, ?_⟩
  funext i
  have hi := congrFun hθ i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [hi, map_mul, RingEquiv.apply_symm_apply, inv_mul_cancel_left₀ bounded_dependence_5]

private theorem zero_set_galois_invariant {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {K : Set ℂ} (hK : ∀ y ∈ K, σ y = y) {f : A → ℂ} (hf : f ∈ homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K)
    {p p' : A} (h : frobenius_data_unitary_approximation_setup X θ σ p p') : f p = 0 ↔ f p' = 0 := by
  obtain ⟨k, P, hP, hc, rfl⟩ := hf
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : map σ.toRingHom P = P := by
    ext m
    simp [coeff_map, hK _ (hc m)]
  have key := eval_map_ring_equiv_zero h hP
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions] at key
  exact key.symm

private theorem alg_closed_subfield_contains_algebraic (K : Subfield ℂ) (hK : IsAlgClosed K) :
    (algebraic_closure_Q_galois_stabilizer_arithmetic : Set ℂ) ⊆ K := by
  intro x hx
  have hxQ : IsIntegral ℚ x := mem_algebraicClosure_iff'.mp hx
  have hxK : IsIntegral K x := hxQ.tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  rw [← hy]
  exact y.2

private theorem algebraic_numbers_countable_irreducible_component_dimension_3 : (algebraic_closure_Q_galois_stabilizer_arithmetic : Set ℂ).Countable :=
  (Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.mp hx

private theorem zero_set_subset_of_domain {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (hW : ring_like_structure_on_relation X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun _ h => h.1

private theorem zero_set_monotone_in_field {A κ : Type} {θ : A → κ → ℂ} {K K' : Set ℂ} (k_subset_k' : K ⊆ K') {W : Set A}
    (hW : homogeneous_span_condition θ K W) : homogeneous_span_condition θ K' W := fun k P hP h_meromorphic_entries =>
  Submodule.span_mono (fun Q hQ => show Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K') ∧ ∀ τ ∈ W, eval (θ τ) Q = 0 from
    ⟨hQ.1, fun m => k_subset_k' (hQ.2.1 m), hQ.2.2⟩) (hW k P hP h_meromorphic_entries)

end matrix_quadratic_form_bounds.F

open MvPolynomial

theorem matrix_quadratic_form_bounds.F.chain_to_matrix_bound : matrix_quadratic_form_bounds.F.height_bound_implications → matrix_quadratic_form_bounds.F.lie_algebra_padic_definitions → matrix_quadratic_form_bounds.F.dimension_equals_height → matrix_quadratic_form_bounds.F.base_case_prop → matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms → matrix_quadratic_form_bounds.F.matrix_bound_from_data := by
  intro hN1 hTR k_div_r_nonneg h_one_le_pow hP2 A κ _ X θ 𝒯 is_toric_image_set sp low_rank_decomposition_circuit_complexity_encoding_3 ζ hM hS
  have filter_dim_monotone : ∀ W W', W ⊆ W' → dim X (G_composition θ) W ≤ dim X (G_composition θ) W' :=
    (hN1 A X (G_composition θ) (k_div_r_nonneg A κ X θ 𝒯 hM).1).2.2.2.1
  have reflect_translate_subset : ∀ K : Set ℂ, (algebraic_closure_Q_galois_stabilizer_arithmetic : Set ℂ) ⊆ K → ∀ p ∈ X, implies_loc X θ K p ⊆ sp p := by
    intro K hK p hp τ hτ
    have homogeneous_submodule_as_span := (hS.least p hp).1
    obtain ⟨hsub, h_ih_result_6⟩ := hS.sub _ homogeneous_submodule_as_span.1
    obtain ⟨T, hT, h_t_filter_eq⟩ := ((h_one_le_pow A κ X θ).1 _ hsub.1).2.1 K (matrix_quadratic_form_bounds.F.zero_set_monotone_in_field hK h_ih_result_6)
    have hp' := homogeneous_submodule_as_span.2
    rw [h_t_filter_eq] at hp' ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp'.2 f hf)⟩
  refine ⟨⟨fun S hS' => (hS.sub S hS').1, fun W hW => ?_⟩, fun K hK p hp => ?_, fun σ hσ => ?_⟩
  · obtain ⟨p, hpW, hWl⟩ := (hP2 A κ X θ 𝒯 hM).1 W algebraic_closure_Q_galois_stabilizer_arithmetic hW matrix_quadratic_form_bounds.F.algebraic_numbers_countable_irreducible_component_dimension_3
    have hpX : p ∈ X := matrix_quadratic_form_bounds.F.zero_set_subset_of_domain hW.1 hpW
    exact ⟨sp p, ⟨(hS.least p hpX).1.1, hWl.trans (reflect_translate_subset _ subset_rfl p hpX)⟩,
      fun S hS' => (hS.least p hpX).2 ⟨hS'.1, hS'.2 hpW⟩⟩
  · have hloc := reflect_translate_subset K (matrix_quadratic_form_bounds.F.alg_closed_subfield_contains_algebraic K hK) p hp
    refine ⟨hloc, fun W hpW hW => ?_⟩
    have hsub := hW.trans hloc
    have hinf : sInf {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X (G_composition θ) S = n} = dim X (G_composition θ) (sp p) := by
      refine le_antisymm (Nat.sInf_le ⟨sp p, (hS.least p hp).1.1, hsub, rfl⟩)
        (le_csInf ⟨_, sp p, (hS.least p hp).1.1, hsub, rfl⟩ ?_)
      rintro n ⟨S, hS', h_tau_3, rfl⟩
      exact filter_dim_monotone _ _ ((hS.least p hp).2 ⟨hS', h_tau_3 hpW⟩)
    simp only [codimension_irreducible_component_dimension_3, hinf]
  · have hσ' : σ.symm ζ = ζ := σ.symm_apply_eq.mpr hσ.symm
    have simulation_exists : relation_structure X (G_composition θ) (frobenius_data_unitary_approximation_setup X θ σ) := by
      refine ⟨fun τ τ' h => ⟨h.1, h.2.1⟩, fun τ hτ => ?_, fun τ' hτ' => ?_, ?_, ?_⟩
      · obtain ⟨τ', h, -⟩ := hS.implies_4 σ hσ τ hτ
        exact ⟨τ', h⟩
      · obtain ⟨τ, h, -⟩ := hS.implies_4 σ.symm hσ' τ' hτ'
        exact ⟨τ, matrix_quadratic_form_bounds.F.galois_relation_symmetric h⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        exact ⟨fun τ => eval (θ τ) (map σ.toRingHom P), ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩,
          fun τ τ' h => (matrix_quadratic_form_bounds.F.eval_map_ring_equiv_zero h hP).symm⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        refine ⟨fun τ => eval (θ τ) (map σ.symm.toRingHom P),
          ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩, fun τ τ' h => ?_⟩
        have key := matrix_quadratic_form_bounds.F.eval_map_ring_equiv_zero h (hP.map σ.symm.toRingHom)
        rw [matrix_quadratic_form_bounds.F.map_ring_equiv_inverse_cancel] at key
        exact key.symm
    have sp_subset_of : ∀ a b, a ∈ X → b ∈ X → sieve_parameter_conditions (θ a) (θ b) → sp a ⊆ sp b := by
      intro a b ha hb h
      have hb' := (hS.least b hb).1
      have ha' : a ∈ sp b :=
        (matrix_quadratic_form_bounds.F.membership_respects_relation (hS.sub _ hb'.1).1.1 ha hb h).2 hb'.2
      exact (hS.least a ha).2 ⟨hb'.1, ha'⟩
    have h_dim_const : ∀ p p', frobenius_data_unitary_approximation_setup X θ σ p p' → dim X (G_composition θ) (sp p') = dim X (G_composition θ) (sp p) := by
      intro p p' h
      obtain ⟨p'', h'', hd⟩ := hS.implies_4 σ hσ p h.1
      have embed_extended_into_augmented : sieve_parameter_conditions (θ p'') (θ p') := matrix_quadratic_form_bounds.F.frac_ring_poly_relation_transitive_irreducible_component_dimension_3 (matrix_quadratic_form_bounds.F.frac_ring_poly_relation_symmetric_irreducible_component_dimension_3 h''.2.2) h.2.2
      have heq : sp p'' = sp p' := (sp_subset_of _ _ h''.2.1 h.2.1 embed_extended_into_augmented).antisymm
        (sp_subset_of _ _ h.2.1 h''.2.1 (matrix_quadratic_form_bounds.F.frac_ring_poly_relation_symmetric_irreducible_component_dimension_3 embed_extended_into_augmented))
      rw [← heq, hd]
    refine ⟨simulation_exists, fun p p' h => ⟨h_dim_const p p' h, fun K hK => ?_⟩⟩
    have mem_iff : ∀ V, ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V → ∀ a b, frobenius_data_unitary_approximation_setup X θ σ a b → (a ∈ V ↔ b ∈ V) := by
      rintro V ⟨T, hT, rfl⟩ a b hab
      exact and_congr (iff_of_true hab.1 hab.2.1)
        (forall₂_congr fun f hf => matrix_quadratic_form_bounds.F.zero_set_galois_invariant hK (hT hf) hab)
    refine ⟨Set.ext fun τ => and_congr_right fun _ => forall₂_congr fun f hf =>
      imp_congr_left (matrix_quadratic_form_bounds.F.zero_set_galois_invariant hK hf h).symm, fun V hV => ⟨mem_iff V hV p p' h, ?_⟩⟩
    rintro ⟨W, hW, h_mem_w, hWV, hdim, homogeneous_submodule_as_span⟩
    have h_teich_first := (hTR A X (G_composition θ) _ simulation_exists).1
    obtain ⟨-, hmem, -, h_mem_22, h_mem_9⟩ := (hTR A X (G_composition θ) _ h_teich_first).2 W hW.1
    have teich_dim_eq : dim X (G_composition θ) (mapped_sub (flip (frobenius_data_unitary_approximation_setup X θ σ)) W) = dim X (G_composition θ) W := by
      simp only [dim, h_mem_9]
    refine ⟨mapped_sub (flip (frobenius_data_unitary_approximation_setup X θ σ)) W, h_mem_22 hW, (hmem p' p h).mp h_mem_w, ?_, teich_dim_eq.symm ▸ hdim, ?_⟩
    · rintro τ ⟨y, hy, hR⟩
      exact (mem_iff V hV τ y hR).mpr (hWV hy)
    · rintro τ ⟨y, hy, hR⟩
      rw [teich_dim_eq, ← h_dim_const τ y hR, ← h_dim_const p p' h]
      exact homogeneous_submodule_as_span y hy
