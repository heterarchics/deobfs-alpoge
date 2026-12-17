import Proofs.transcendence_basis_transfer_2
import Proofs.adjoin_valuation_bounds

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.discriminant_field_independence
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Set
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section
variable {k Ω R L B Λ S I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field B] [Algebra Ω R] [Algebra Ω L] [Algebra Ω B] {r : ℕ} (ψ : Fin r → R)
theorem reindexing_preserves_independence [Fintype I] [Fintype I'] {ι : I → R →ₐ[Ω] L} (h : derivation_extension_data ι) (e : I' ≃ I) : derivation_extension_data (ι ∘ e) :=
  ⟨(e.iSup_comp (g := fun i => (ι i).fieldRange)).trans h.1, by rw [Fintype.card_congr e]; exact h.2⟩
variable [Fintype Λ]
theorem discriminant_product_decomposition [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) : single_element ψ ι = ∏ l, single_element ψ (ι ∘ weight_of_pair l) := Fintype.prod_prod_type _
theorem discriminant_permutation_decomposition [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) (π : Λ → Equiv.Perm (S × Fin r)) : single_element ψ (ι ∘ perm_on_tagged_product π) = ∏ l, single_element ψ ((ι ∘ weight_of_pair l) ∘ π l) :=
  (discriminant_product_decomposition ψ _).trans (Finset.prod_congr rfl fun l _ => congrArg (single_element ψ) (perm_tagged_product_commutes π ι l))
theorem discriminant_field_extension_monotone (F : Type) [Field F] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (ι : Λ × Fin r → R →ₐ[Ω] L) : ∀ x ∈ Φ k ψ ι, x ∈ Φ F ψ ι :=
  show Φ k ψ ι ≤ (Φ F ψ ι).restrictScalars k from adjoin_le_iff.2 (subset_adjoin F _)
variable [Algebra k B] [Algebra k L] (α : B →ₐ[k] L) {j : Λ × Fin r → R →ₐ[Ω] B} {j' : Λ × Fin r → R →ₐ[Ω] L}
theorem ring_hom_wedderburn_compatibility (h : ∀ i a, α (j i a) = j' i a) : α (single_element ψ j) = single_element ψ j' :=
  ring_hom_prod_det_eq (α : B →+* L) (fun l a b => j (l, a) (ψ b)) (fun l a b => j' (l, a) (ψ b)) fun l a b => h (l, a) (ψ b)
theorem discriminant_ratio_respects_pointwise_equality (h : ∀ i a, α (j i a) = j' i a) (π : Equiv.Perm (Λ × Fin r)) : α (single_element ψ (j ∘ π) / single_element ψ j) = single_element ψ (j' ∘ π) / single_element ψ j' := by
  rw [map_div₀, ring_hom_wedderburn_compatibility ψ α h, ring_hom_wedderburn_compatibility ψ α (j := j ∘ π) (j' := j' ∘ π) fun i => h (π i)]
theorem discriminant_field_monotone_under_map (h : ∀ i a, α (j i a) = j' i a) : ∀ x ∈ Φ k ψ j, α x ∈ Φ k ψ j' :=
  show Φ k ψ j ≤ (Φ k ψ j').comap α from adjoin_le_iff.2 (range_subset_iff.2 fun π =>
    show α (single_element ψ (j ∘ π) / single_element ψ j) ∈ Φ k ψ j' from subset_adjoin _ _ ⟨π, (discriminant_ratio_respects_pointwise_equality ψ α h π).symm⟩)
end

theorem kernel_induced_distance {F L B σ Λ P Q T : Type} [Field F] [Field L] [Field B] [Algebra F L] [Algebra F B] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] [Fintype T]
    {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ} (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) (w₀ : T → B)
    (w : Λ ⊕ Fin (c * C + c) → T → L) (embed_torsion : ∀ l a, w l a = α l (w₀ a)) {f : B} (hf : f ∈ Submodule.span F (range ρ) ^ C) (hw : ∀ a, f * w₀ a ∈ Submodule.span F (range ρ) ^ C)
    {G : L} {h : O.ValueGroup} (g1 : cone_small_valuation D O m G (h ^ c)) (g2 : ∀ q, cone_small_valuation D O m (G * x q) (h ^ c)) (eta2_over_eta3_cubed : ∀ π : _ → P, cone_small_valuation D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ ht (w l) O) : cone_small_valuation D O (C * m + m) (G ^ C * (∏ l, α l f) * G) (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹ := by
  obtain ⟨u, hu, u0, exists_derivative_operator⟩ := height_attained x O
  choose v fatou_component v0 ev using fun l => height_attained (w l) O
  have h1 : cone_small_valuation D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  have h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = α l f * v l := fun l => by
    rcases fatou_component l with e | ⟨a, e⟩
    · exact ⟨f, hf, by rw [e, mul_one]⟩
    · exact ⟨_, hw a, by rw [map_mul, ← e, embed_torsion]⟩
  choose f' hf' eval_shifted using h2
  have h3 : cone_small_valuation D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := pred_submodule_pow (o := o) le_rfl C (component_eval_map α ρ G (pred_submodule D m (h ^ c) F o) eta2_over_eta3_cubed C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, exists_derivative_operator, Finset.prod_congr rfl fun l _ => ev l, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine valuation_comap_monotone ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (height_pos_derivation_approximation_framework _ _).ne')
    have := Finset.pow_card_le_prod Finset.univ (fun l => ht (w (.inr l)) O) _ fun l _ => hb (.inr l)
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => eval_shifted l, cancel_product_scaling _ _ _ u0 v0] at h4

section
variable {F Ω R B L Λ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Field L] [Algebra F Ω] [Algebra Ω R] [Algebra F R] [IsScalarTower F Ω R]
  [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Algebra Ω L] [Algebra F L] [IsScalarTower F Ω L] [Fintype Λ] {r s : ℕ} {ψ : Fin r → R}
theorem gen (hC : matrix_rank_condition) (cubic_polynomial_derivation_existence_localization : field_extension_finitely_generated Ω R) (ge : algebraic_elements_in_bottom Ω R) (bi : psi_conditions Ω ψ) (hs : 4 ≤ s) {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (h_reindex_indep : derivation_extension_data ι) (l : Λ)
    (E₀ : IntermediateField (Φ F ψ ι) L) (h : ∀ i a, ι (weight_of_pair l i) a ∈ E₀) : E₀ = ⊤ := by
  obtain ⟨-, -, cr⟩ := hC F Ω R cubic_polynomial_derivation_existence_localization ge r ψ bi _ L ι h_reindex_indep
  obtain ⟨e⟩ := pair_shift (s := s) (by omega) bi.1
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField Ω L, ∀ x, x ∈ E ↔ x ∈ E₀ := ⟨E₀.toSubfield.toIntermediateField fun a => by
    rw [← (ι (weight_of_pair l (e none))).commutes a]; exact h _ _, fun _ => Iff.rfl⟩
  have cd : 4 ≤ Fintype.card (Λ × Fin s) := hs.trans ((Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective (Prod.mk l) (Prod.mk_right_injective l)))
  obtain ⟨A, -, hA, hz⟩ := cr cd (e.trans (weight_of_pair l))
  have h1 : ⨆ i, (ι ((e.trans (weight_of_pair l)) i)).fieldRange ≤ E := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact (hE _).2 (h (e i) a)
  have h2 : ⊤ ≤ E := h_reindex_indep.1.ge.trans (iSup_le fun p => by
    obtain ⟨c', ν, hν, h⟩ := hz p
    exact frame_point_map bi.2.2 E (ι p) A (fun a b => h1 (hA a b)) c' ν (fun a => (hE _).2 (E₀.algebraMap_mem ⟨ν a, hν a⟩)) h)
  exact eq_top_iff.2 fun x _ => (hE x).1 (h2 trivial)

theorem lifting_algebra_homomorphism_from_slices (hP : steinberg_definition) (hC : matrix_rank_condition) (cubic_polynomial_derivation_existence_localization : field_extension_finitely_generated Ω R) (ge : algebraic_elements_in_bottom Ω R) (bi : psi_conditions Ω ψ) {j : Fin s × Fin r → R →ₐ[Ω] B} (pj : derivation_extension_data j)
    {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (h_reindex_indep : derivation_extension_data ι) (l : Λ) : ∃ (α : B →ₐ[F] L) (β : Φ F ψ j →+* Φ F ψ ι), (∀ i a, α (j i a) = (ι ∘ weight_of_pair l) i a) ∧
      (∀ a, α (algebraMap Ω B a) = algebraMap Ω L a) ∧ ∀ a, algebraMap _ L (β a) = (α : B →+* L) (algebraMap _ B a) := by
  have := char_zero_extension F Ω
  obtain ⟨-, -, -, -, -, -, pB⟩ := hP.2 Ω R cubic_polynomial_derivation_existence_localization ge B _ j pj
  obtain ⟨-, le, -⟩ := hC F Ω R cubic_polynomial_derivation_existence_localization ge r ψ bi _ L ι h_reindex_indep
  obtain ⟨α, hα⟩ := pB L _ ι (weight_of_pair l) h_reindex_indep
  exact ⟨α.restrictScalars F, ((α : B →+* L).comp (algebraMap (Φ F ψ j) B)).codRestrict _ fun a =>
    le _ (weight_of_pair l) (discriminant_field_monotone_under_map ψ (α.restrictScalars F) (j' := ι ∘ weight_of_pair l) hα a a.2), hα, α.commutes, fun _ => rfl⟩

omit [CharZero F] [Algebra F Ω] [Algebra F R] [IsScalarTower F Ω R] [IsScalarTower F Ω B] [IsScalarTower F Ω L] in
theorem prod_card_bound {j : Fin s × Fin r → R →ₐ[Ω] B} {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (α : Λ → B →ₐ[F] L) (hα : ∀ l i a, α l (j i a) = (ι ∘ weight_of_pair l) i a)
    (π : Λ → Equiv.Perm (Fin s × Fin r)) : ∏ l, α l (single_element ψ (j ∘ π l) / single_element ψ j) = single_element ψ (ι ∘ perm_on_tagged_product π) / single_element ψ ι := by
  rw [Finset.prod_congr rfl fun l _ => discriminant_ratio_respects_pointwise_equality ψ (α l) (hα l) (π l), Finset.prod_div_distrib, discriminant_permutation_decomposition, discriminant_product_decomposition ψ ι]
end

theorem adjoin_generator_implies_algebraic {K L : Type} [Field K] [Field L] [Algebra K L] {θ : L} {χ : Polynomial K} (h : adjoin K {θ} = ⊤) (m : χ.Monic) (e : Polynomial.aeval θ χ = 0) :
    Algebra.IsAlgebraic K L := ⟨fun x => algebraic_preserved_under_ring_hom_discriminant_field_independence (F := K) (RingHom.id L) (S := {θ}) (fun a => isAlgebraic_algebraMap a) (by
    rintro _ rfl
    exact ⟨_, m.ne_zero, e⟩) ((adjoin_top_is_algebraic h).isAlgebraic x)⟩

set_option maxHeartbeats 400000 in
theorem rank_bound_induction (hP : steinberg_definition) (hD : height_property_from_product_bound) (hC : matrix_rank_condition) {F Ω R B : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] (tangent_struct : field_extension_finitely_generated F Ω) (cubic_polynomial_derivation_existence_localization : field_extension_finitely_generated Ω R) (ge : algebraic_elements_in_bottom Ω R) {r : ℕ} {ψ : Fin r → R} (bi : psi_conditions Ω ψ)
    {m l s : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : derivation_extension_data j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) :
    ∃ M M' : ℕ, 0 < M ∧ universal_embedding_property F Ω R (((Fin M ⊕ Fin M') × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → tangent_space_structure z D → (∀ π : Equiv.Perm (((Fin M ⊕ Fin M') × Fin s) × Fin r), full_diophantine_data D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • single_element ψ (ι ∘ π))) →
      transcendence_basis_derivation_property F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  have := char_zero_extension F Ω
  have := char_zero_extension F (Φ F ψ j)
  obtain ⟨spec_inclusion_to_invertible_subalgebra, -⟩ := hP.2 Ω R cubic_polynomial_derivation_existence_localization ge B _ j pj
  obtain ⟨ring_int_embedding, -⟩ := hC F Ω R cubic_polynomial_derivation_existence_localization ge r ψ bi _ B j pj
  have : FiniteDimensional (Φ F ψ j) B := field_extension_finitely_generated.fin (field_extension_finitely_generated.top (Φ F ψ j) (field_extension_finitely_generated.trans tangent_struct spec_inclusion_to_invertible_subalgebra))
  obtain ⟨θ, χ, T, hT⟩ := exists_extension_with_degree_bound (K := Φ F ψ j) (algebraMap Ω B ∘ b)
  obtain ⟨C, f, pair_zero_eq_encode_decode_state, hf, hw⟩ := den (F := F) (fun π : Equiv.Perm (Fin s × Fin r) => single_element ψ (j ∘ π) / single_element ψ j)
    ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self ring_int_embedding]⟩ (fun a : T => algebraMap _ B a.1) fun a => a.1.2
  have pos : 0 < C * m + m := Nat.add_pos_right _ hm
  refine ⟨C * m + m, c * C + c, pos, fun L _ _ _ _ ι h_reindex_indep σ _ _ z D g degree_bound_s teichmuller_rep_eval hg => ?_⟩
  obtain ⟨index_three, -⟩ := hC F Ω R cubic_polynomial_derivation_existence_localization ge r ψ bi _ L ι h_reindex_indep
  choose α β hα cα hβ using lifting_algebra_homomorphism_from_slices (F := F) hP hC cubic_polynomial_derivation_existence_localization ge bi pj h_reindex_indep
  choose l1 q_times_H1_times_exp_le_H1_pi H1_pi_plus_terms_le_exp_T cp_log_q_times_H1_pi_le_q_times using fun l => hT (Φ F ψ ι) L (β l) (α l) (hβ l)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC cubic_polynomial_derivation_existence_localization ge bi hs h_reindex_indep l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp (l1 l (j i a))
  have residue_field_ring_hom_composition := adjoin_generator_implies_algebraic (top (.inl ⟨0, pos⟩)) (q_times_H1_times_exp_le_H1_pi _) (H1_pi_plus_terms_le_exp_T _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin (C * m + m) ⊕ Fin (c * C + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = single_element ψ (ι ∘ π) / single_element ψ ι :=
    ⟨fun π => ⟨single_element ψ (ι ∘ π) / single_element ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have eval_option_sum : adjoin F (range x) = ⊤ := adjoin_range_eq_top_discriminant_field_independence (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  have quaternion_complex_linear_matrix : g • single_element ψ ι ≠ 0 := smul_ne_zero degree_bound_s index_three
  have wronskian_valuation_bounds : (g • single_element ψ ι) ^ C * (∏ l, α l f) * (g • single_element ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ quaternion_complex_linear_matrix) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 pair_zero_eq_encode_decode_state)) quaternion_complex_linear_matrix
  have cylinder_indicator : ∀ l, ∃ (θ : L) (χ : Polynomial (Φ F ψ ι)), adjoin (Φ F ψ ι) {θ} = ⊤ ∧ ∀ O, Over F O → (∀ a : T, algebraMap _ L (β l a) ∈ O) → etale_coordinate_sections O θ χ :=
    fun l => ⟨_, _, top l, fun O _ h => ⟨q_times_H1_times_exp_le_H1_pi l, H1_pi_plus_terms_le_exp_T l, (cp_log_q_times_H1_pi_le_q_times l O).2 h⟩⟩
  refine ⟨hD F (Φ F ψ ι) L σ T _ z D x _ (fun l a => β (.inl l) a) _ teichmuller_rep_eval (adjoin_top_is_algebraic eval_option_sum) residue_field_ring_hom_composition pos wronskian_valuation_bounds (fun l => cylinder_indicator (.inl l)) fun O o => ?_, residue_field_ring_hom_composition⟩
  have h0 : ∀ π : Equiv.Perm _, cone_small_valuation D O m (g • single_element ψ ι * (single_element ψ (ι ∘ π) / single_element ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ index_three]
    exact hg π O o
  have h1 : cone_small_valuation D O m (g • single_element ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  exact kernel_induced_distance o.2 α _ (algebraMap _ L ∘ x) _ (fun l => algebraMap _ L ∘ fun a : T => β l a) (fun l a => hβ l a) hf hw h1
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [prod_card_bound α hα π]; exact h0 _) fun l => ht_monotone_in_diameter (height_one_le_derivation_approximation_framework _ _) fun i =>
      (congrArg O.valuation (cα l (b i))).ge.trans ((cp_log_q_times_H1_pi_le_q_times l O).1 _ (height_one_le_derivation_approximation_framework _ O) (valuation_le_height (algebraMap _ L ∘ fun a : T => β l a) O) i)

theorem height_property_via_embedding_chain : derivation_approximation_framework.emptiness_of_extension := by
  intro hF _ hR hP hD hN hC hU hB Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb teichmuller_rep_eval ge gt
  classical
  have := char_zero_extension dual_algebraic_closure_Q Ω
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := hB Ω R τ κ t y D tangent_struct tb teichmuller_rep_eval ge gt
  let p : Set τ → Prop := fun A => ∀ (Λ : Type) [Fintype Λ], universal_embedding_property dual_algebraic_closure_Q Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ dual_algebraic_closure_Q ψ ι) (algebraMap Ω L ∘ t) A
  obtain ⟨A, -, max_valuation⟩ := Finite.exists_le_maximal (p := p) (a := ∅) fun Λ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  obtain ⟨F, n, s, e, hs, top, transcendence_basis_extraction, h_teichmuller_rep⟩ := step_indicator_diff_orthogonal_pair_lattice_steps tb A
  have := char_zero_extension dual_algebraic_closure_Q F
  have exponential_map_definition : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have finrank_eigenspace_bound_and_ker_condition : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := exponential_map_definition L i hi
    exact intermediate_field_element_is_algebraic (ha ▸ E.algebraMap_mem a)
  have ev : ∀ i, ∃ s₀, ∀ s ≥ s₀, ∀ (L : Type) [Field L] [Algebra Ω L] (ι : Fin s × Fin r → R →ₐ[Ω] L), derivation_extension_data ι → IsAlgebraic (Φ F ψ ι) (algebraMap Ω L (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact ⟨0, fun s _ L _ _ ι _ => finrank_eigenspace_bound_and_ker_condition L _ i hi⟩
    by_contra q
    refine hi (max_valuation.2 (y := insert i A) (fun Λ _ L _ _ _ _ ι h_reindex_indep => by_contra fun nd => q ⟨Fintype.card Λ, fun s hs L' _ _ ι' local_hyp => ?_⟩) (subset_insert _ _) (mem_insert _ _))
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin s]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, graph_subalgebra⟩ := hP.2 Ω R teichmuller_rep_eval.fg ge L _ ι h_reindex_indep
    obtain ⟨α, hα⟩ := graph_subalgebra L' _ ι' ε local_hyp
    obtain ⟨-, le, -⟩ := hC F Ω R teichmuller_rep_eval.fg ge r ψ bi (Fin s) L' ι' local_hyp
    have n1 : IsAlgebraic (adjoin (Φ dual_algebraic_closure_Q ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨max_valuation.1 Λ L ι h_reindex_indep, h⟩))
    have a1 : ∀ a : Φ dual_algebraic_closure_Q ψ ι, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') (algebraMap _ L a)) := fun a =>
      intermediate_field_element_is_algebraic (le Λ ε (discriminant_field_monotone_under_map ψ (α.restrictScalars F) (j' := ι' ∘ ε) hα a (discriminant_field_extension_monotone ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i'))).mpr (finrank_eigenspace_bound_and_ker_condition L' _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i))).mp (algebraic_preserved_under_ring_hom_discriminant_field_independence (α : L →+* L') a1 a2 n1)
  choose s₀ h₀ using ev
  obtain ⟨s₁, h₁⟩ := hU F Ω R teichmuller_rep_eval.fg ge r ψ bi gt
  obtain ⟨N, h4, h5, reduction_coordinate_height_dichotomy⟩ : ∃ N, 4 ≤ N ∧ s₁ ≤ N ∧ ∀ i, s₀ i ≤ N :=
    ⟨4 + s₁ + Finset.univ.sup s₀, by omega, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R teichmuller_rep_eval.fg (Fin N × Fin r)
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : dual_algebraic_closure_Q, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap dual_algebraic_closure_Q Ω d)) := fun d => intermediate_field_element_is_algebraic ((Φ F ψ j).algebraMap_mem (algebraMap dual_algebraic_closure_Q F d))
    have a2 : ∀ a ∈ range t, IsAlgebraic (Φ F ψ j) (algebraMap Ω B a) := forall_mem_range.2 fun i => h₀ i N (reduction_coordinate_height_dichotomy i) B j pj
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => algebraic_preserved_under_ring_hom_discriminant_field_independence (algebraMap Ω B) a1 a2 (tb.isAlgebraic_field.isAlgebraic a)
    have a_le_t_minus_invR_times_J_with_Q : Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B := h₁ N h5 B j pj
    exact ⟨fun x => algebraic_preserved_under_ring_hom_discriminant_field_independence (RingHom.id B) a3 (fun x hx => intermediate_field_element_is_algebraic hx) (a_le_t_minus_invR_times_J_with_Q.isAlgebraic x)⟩
  obtain ⟨M, M', hM, extended_model⟩ := rank_bound_induction hP hD hC (field_extension_finitely_generated.top F tangent_struct) teichmuller_rep_eval.fg ge bi c hm b h4 j pj al
  obtain ⟨g, degree_bound_s, hg⟩ := hb ((Fin M ⊕ Fin M') × Fin N)
  refine ⟨Fintype.card (((Fin M ⊕ Fin M') × Fin N) × Fin r), Fintype.card_pos_iff.2 ⟨((.inl ⟨0, hM⟩, ⟨0, by omega⟩), ⟨0, bi.1⟩)⟩, fun L _ _ _ _ ι₀ p₀ => ?_⟩
  obtain ⟨ι, h_reindex_indep⟩ : ∃ ι : ((Fin M ⊕ Fin M') × Fin N) × Fin r → R →ₐ[Ω] L, derivation_extension_data ι := ⟨_, reindexing_preserves_independence p₀ (Fintype.equivFin _)⟩
  obtain ⟨fL, -, -, h_convex_comb_3, -⟩ := hP.2 Ω R teichmuller_rep_eval.fg ge L _ ι h_reindex_indep
  have eval_mv_poly_times_discriminant_power : field_extension_finitely_generated dual_algebraic_closure_Q L := field_extension_finitely_generated.trans tangent_struct fL
  obtain ⟨D', h_d_exists_2, -⟩ := (hF F L (field_extension_finitely_generated.top F eval_mv_poly_times_discriminant_power) _ (Z (fun i : ↥Aᶜ => t i) y ι) (transcendence_basis_glue h_teichmuller_rep (h_convex_comb_3 κ y teichmuller_rep_eval.tb))).1
  obtain ⟨g1, g2⟩ := extended_model L ι h_reindex_indep _ _ D' g degree_bound_s h_d_exists_2 fun π O o => by
    obtain ⟨-, -, -, valuation_bound_fn, -⟩ := hP.2 Ω R teichmuller_rep_eval.fg ge L _ (ι ∘ π) (reindexing_preserves_independence h_reindex_indep π)
    obtain ⟨D₁, f₁, -⟩ := (hF dual_algebraic_closure_Q L eval_mv_poly_times_discriminant_power _ (Z t y (ι ∘ π)) (transcendence_basis_glue tb (valuation_bound_fn κ y teichmuller_rep_eval.tb))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact exponential_map_definition L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR dual_algebraic_closure_Q F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact h_d_exists_2) e2).2 O o _ _ _).1 (hg L _ (reindexing_preserves_independence h_reindex_indep π) D₁ f₁ O o.val_tendsto_inf)
  have independent_2 : AlgebraicIndependent (Φ dual_algebraic_closure_Q ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (max_valuation.1 _ L ι h_reindex_indep) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, eval_alg_hom, alg_hom_def⟩ := trdeg_eq_via_adjoin_embedding (W := Φ dual_algebraic_closure_Q ψ ι) (E := Φ F ψ ι) rfl rfl transcendence_basis_extraction independent_2
  refine ⟨Φ dual_algebraic_closure_Q ψ ι, hN dual_algebraic_closure_Q F (Φ F ψ ι) (Φ dual_algebraic_closure_Q ψ ι) φ n s transcendence_basis_extraction.1 top (adjoin_finite_is_finitely_generated (E := Φ dual_algebraic_closure_Q ψ ι) rfl) ⟨eval_alg_hom, alg_hom_def⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ dual_algebraic_closure_Q ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => intermediate_field_element_is_algebraic (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => single_element ψ (ι ∘ π) / single_element ψ ι, IsAlgebraic (adjoin Ω (Φ dual_algebraic_closure_Q ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => intermediate_field_element_is_algebraic (subset_adjoin Ω _ (subset_adjoin dual_algebraic_closure_Q _ h))
  exact algebraic_preserved_under_ring_hom_discriminant_field_independence (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end derivation_approximation_framework.discriminant_field_independence
