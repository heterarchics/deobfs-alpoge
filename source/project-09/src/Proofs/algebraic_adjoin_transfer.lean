module
public import Proofs.height_bound_algebraic_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_algebraic_independence
open NumberField Height Module diophantine_approximation_height_bounds MvPolynomial

private theorem algebraic_injective_base_change {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Algebra A L]
    [Algebra B L] (f : A →+* B) (hf : Function.Injective f) (hc : ∀ a, algebraMap B L (f a) = algebraMap A L a)
    {x : L} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  have hcomp : (algebraMap B L).comp f = algebraMap A L := RingHom.ext hc
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def, hpx]

private theorem is_algebraic_of_subfield_extension {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {E₁ : IntermediateField ℚ L}
    {E₂ : IntermediateField κ L} (h : ∀ x ∈ E₁, x ∈ E₂) {y : L} (hy : IsAlgebraic E₁ y) : IsAlgebraic E₂ y :=
  algebraic_injective_base_change
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (by have := congrArg Subtype.val hab; exact this)) (fun _ => rfl) hy

private theorem algebraic_subalgebra_to_intermediate_field {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {S : Subalgebra κ L}
    {E : IntermediateField ℚ L} (h : ∀ x ∈ S, x ∈ E) {y : L} (hy : IsAlgebraic S y) : IsAlgebraic E y :=
  algebraic_injective_base_change
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (by have := congrArg Subtype.val hab; exact this)) (fun _ => rfl) hy

private theorem algebraic_adjoin_transfer {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {S U : Set L}
    (hS : ∀ x ∈ S, x ∈ Set.range (algebraMap κ L) ∨ x ∈ U) {y : L}
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ S) y) : IsAlgebraic (IntermediateField.adjoin κ U) y := by
  have hsub : ∀ x ∈ IntermediateField.adjoin ℚ S, x ∈ IntermediateField.adjoin κ U := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin ℚ S).toSubfield := hx
    rw [IntermediateField.adjoin_toSubfield] at hx'
    refine (Subfield.closure_le (t := (IntermediateField.adjoin κ U).toSubfield)).mpr ?_ hx'
    rintro _ (⟨q, rfl⟩ | hxS)
    · show algebraMap ℚ L q ∈ IntermediateField.adjoin κ U
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
    · rcases hS _ hxS with ⟨a, rfl⟩ | hU
      · exact IntermediateField.algebraMap_mem _ a
      · exact IntermediateField.subset_adjoin _ _ hU
  exact is_algebraic_of_subfield_extension hsub hy

private theorem adjoin_generators_is_top_height_bound_algebraic_independence {P : Pair} (𝒰 : pair_nonvanishing_indexed_family P) : IntermediateField.adjoin ℚ (Set.range 𝒰.gen) = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← P.adjoin_eq_top_2, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩

private theorem number_field_discriminant_log_bound (F : Type) [Field F] [NumberField F] : 0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem covering_implies_positive {P : Pair} {𝒰 : pair_nonvanishing_indexed_family P} {ε ρ : ℝ} (hρ : 0 < ρ) {F : Type} [Field F]
    [NumberField F] {z : valuation_data_diophantine_approximation_framework_2 P.K F} (boolean_component_weight : 𝒰.height_bound_condition_height_bound_generator_system ε ρ z) : 0 < loc_scale P z :=
  pos_of_mul_pos_right ((number_field_discriminant_log_bound F).trans_le boolean_component_weight.1) hρ.le

private theorem condition_monotone_in_a {P : Pair} {𝒰 : pair_nonvanishing_indexed_family P} {ε ρ ρ' : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ ρ') {F : Type}
    [Field F] [NumberField F] {z : valuation_data_diophantine_approximation_framework_2 P.K F} (boolean_component_weight : 𝒰.height_bound_condition_height_bound_generator_system ε ρ z) : 𝒰.height_bound_condition_height_bound_generator_system ε ρ' z :=
  ⟨boolean_component_weight.1.trans (mul_le_mul_of_nonneg_right hle (covering_implies_positive hρ boolean_component_weight).le), boolean_component_weight.2⟩

private def fin_to_finsupp_exponent {r e : ℕ} (α : Fin r → Fin (e + 1)) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (α j : ℕ)

@[simp] private theorem to_finsupp_apply {r e : ℕ} (α : Fin r → Fin (e + 1)) (j : Fin r) : fin_to_finsupp_exponent α j = α j := rfl

private theorem to_finsupp_injective {r e : ℕ} : Function.Injective (fin_to_finsupp_exponent : (Fin r → Fin (e + 1)) → Fin r →₀ ℕ) := by
  intro α β h
  funext j
  exact Fin.ext (by simpa using DFunLike.congr_fun h j)

private def multivariate_encoding_polynomial {γ σ : Type} {r : ℕ} (e : ℕ) (T : Fin r → σ) :
    MvPolynomial ((γ ⊕ (Fin r → Fin (e + 1))) ⊕ σ) ℤ :=
  ∑ α : Fin r → Fin (e + 1), X (Sum.inl (Sum.inr α)) * ∏ j, X (Sum.inr (T j)) ^ (α j : ℕ)

private theorem multivariate_encoding_polynomial_aeval {γ σ L : Type} [CommRing L] {r : ℕ} (e : ℕ) (T : Fin r → σ)
    (c : γ ⊕ (Fin r → Fin (e + 1)) → L) (v : σ → L) :
    aeval (Sum.elim c v) (multivariate_encoding_polynomial (γ := γ) e T) = ∑ α : Fin r → Fin (e + 1), c (Sum.inr α) * ∏ j, v (T j) ^ (α j : ℕ) := by
  simp [multivariate_encoding_polynomial, map_sum, map_mul, map_prod, map_pow, aeval_X]

private theorem sum_elim_map_inl_id {γ γ' σ L : Type} (c : γ ⊕ γ' → L) (w : σ → L) :
    Sum.elim c w ∘ Sum.map Sum.inl id = Sum.elim (c ∘ Sum.inl) w := by
  funext x
  rcases x with j | i <;> rfl

private def pad_to_width {L : Type} [Zero L] {r s : ℕ} (u : Fin r → L) : Fin s → L :=
  fun i => if hi : (i : ℕ) < r then u ⟨i, hi⟩ else 0

private theorem pad_to_length_castLE_comp {L : Type} [Zero L] {r s : ℕ} (hrs : r ≤ s) (u : Fin r → L) :
    pad_to_width u ∘ Fin.castLE hrs = u := by
  funext j
  simp [pad_to_width, Fin.castLE]

private theorem not_alg_indep_from_relation {κ L : Type} [Field κ] [Field L] [Algebra κ L] {r s e : ℕ}
    (hrs : r ≤ s) (u : Fin r → L) (a : (Fin r → Fin (e + 1)) → κ) (α₀ : Fin r → Fin (e + 1)) (hα : a α₀ ≠ 0)
    (hrel : ∑ α : Fin r → Fin (e + 1), algebraMap κ L (a α) * ∏ j, u j ^ (α j : ℕ) = 0) :
    ¬ AlgebraicIndependent κ (pad_to_width (s := s) u) := by
  intro hind
  have hQ : rename (Fin.castLE hrs) (∑ α, monomial (fin_to_finsupp_exponent α) (a α)) = 0 := by
    apply hind.eq_zero_of_aeval_eq_zero
    rw [aeval_rename, pad_to_length_castLE_comp]
    simpa [map_sum, aeval_monomial, Finsupp.prod_fintype] using hrel
  have h_log_height_nonneg := rename_injective _ (Fin.castLE_injective hrs) (hQ.trans (map_zero _).symm)
  have hcoeff := congrArg (fun p : MvPolynomial (Fin r) κ => p.coeff (fin_to_finsupp_exponent α₀)) h_log_height_nonneg
  simp [MvPolynomial.coeff_monomial, to_finsupp_injective.eq_iff] at hcoeff
  exact hα hcoeff

private theorem ideal_membership_encoding (exchange : algebraic_dependence_transfer_height_bound_algebraic_independence) {γ σ : Type} {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)}
    {h₂ : MvPolynomial (γ ⊕ σ) ℤ} {r s e : ℕ} (hrs : r ≤ s) (T : Fin r → σ)
    (halg : ∀ (L : Type) [Field L] [CharZero L] (v' : γ ⊕ σ → L), (∀ f ∈ I, aeval v' f = 0) → aeval v' h₂ ≠ 0 →
      ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ Sum.map id T))) (v' i))
    (α₀ : Fin r → Fin (e + 1)) :
    bounded_algebraic_independence_condition (I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {multivariate_encoding_polynomial (γ := γ) e T})
      (rename (Sum.map Sum.inl id) h₂ * X (Sum.inl (Sum.inr α₀))) s := by
  intro L _ _ c w hon T'
  obtain ⟨hI', kernel_nonzero⟩ := hon
  have hsub : ∀ f ∈ I, aeval (Sum.elim (c ∘ Sum.inl) w) f = 0 := by
    intro f hf
    have := hI' _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))
    rwa [aeval_rename, sum_elim_map_inl_id] at this
  rw [map_mul, aeval_rename, sum_elim_map_inl_id, aeval_X] at kernel_nonzero
  have left_factor_ne_zero := left_ne_zero_of_mul kernel_nonzero
  have hα : c (Sum.inr α₀) ≠ 0 := right_ne_zero_of_mul kernel_nonzero
  have hrel := hI' _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  rw [multivariate_encoding_polynomial_aeval] at hrel
  have h_algebraic_independence := halg L (Sum.elim (c ∘ Sum.inl) w) hsub left_factor_ne_zero
  have ht : ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (pad_to_width (s := s) (w ∘ T)) :=
    not_alg_indep_from_relation hrs (w ∘ T)
      (fun α => ⟨c (Sum.inr α), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩) α₀
      (fun h0 => hα (by have := congrArg Subtype.val h0; exact this)) hrel
  refine exchange (IntermediateField.adjoin ℚ (Set.range c)) L s (pad_to_width (w ∘ T)) (w ∘ T') ht fun i => ?_
  have hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim (c ∘ Sum.inl) w ∘ Sum.map id T)))
      (w (T' i)) := h_algebraic_independence (Sum.inr (T' i))
  refine algebraic_adjoin_transfer ?_ hy
  rintro _ ⟨j | j, rfl⟩
  · exact Or.inl ⟨⟨c (Sum.inl j), IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩⟩, rfl⟩
  · exact Or.inr ⟨Fin.castLE hrs j, congrFun (pad_to_length_castLE_comp hrs (w ∘ T)) j⟩

theorem main_theorem_from_inductive_step : second_chain_implication := by
  intro point instance_construction_discriminant_height_main exchange generic_matrix_determinant_polynomials_and_computability 𝒟 relation P 𝒰 ε hε s below γ _ I h hprime hdom hh last_component_2
  classical
  obtain ⟨Φ, c, ι, T, hκ, hT, htop, hI⟩ := generic_matrix_determinant_polynomials_and_computability P.K γ 𝒰.witt_eval2_map_commute 𝒰.gen (adjoin_generators_is_top_height_bound_algebraic_independence 𝒰) I hprime hdom
  have hs : Φ.s ≤ s := by
    by_contra hlt
    have hle : s + 1 ≤ Φ.s := by omega
    have hon : vanishing_with_nonvanishing_polynomial I h c (ι ∘ 𝒰.gen) := ⟨fun f hf => (hI f).mpr hf, fun h0 => hh ((hI h).mp h0)⟩
    have hb := Φ.basis.1.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    rw [hκ, hT] at hb
    exact last_component_2 Φ.K c (ι ∘ 𝒰.gen) hon (T ∘ Fin.castLE hle) hb
  obtain ⟨G₀, G, e, hrel⟩ := relation P 𝒰 ε hε γ Φ c ι (𝒰.gen ∘ T) hκ hT htop
  obtain ⟨h₁, hh₁, hspec⟩ := point Φ.K (γ ⊕ 𝒰.witt_eval2_map_commute) (Sum.elim c (ι ∘ 𝒰.gen)) htop G
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T)))
      (Sum.elim c (ι ∘ 𝒰.gen) i) := by
    intro i
    have h_ce_upper : IntermediateField.adjoin ℚ (Set.range c) ≤
        IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩
    have hle : (Algebra.adjoin Φ.κ (Set.range Φ.T)).toSubring ≤
        (IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T))).toSubalgebra.toSubring := by
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
      · have ha : (a : Φ.K) ∈ IntermediateField.adjoin ℚ (Set.range c) := by
          rw [← hκ]
          exact a.2
        exact h_ce_upper ha
      · rw [hT]
        exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩
    exact algebraic_subalgebra_to_intermediate_field (fun x hx => hle hx) (Φ.basis.isAlgebraic.isAlgebraic _)
  obtain ⟨h₂, hh₂, third_component⟩ :=
    instance_construction_discriminant_height_main Φ.K (γ ⊕ 𝒰.witt_eval2_map_commute) (γ ⊕ Fin Φ.s) (Sum.elim c (ι ∘ 𝒰.gen)) (Sum.map id T) halg
  have weighted_monomial_function : ∀ α₀ : Fin Φ.s → Fin (e + 1), 𝒰.ideal_height_property 𝒟 ε
      (I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {multivariate_encoding_polynomial (γ := γ) e T})
      (rename (Sum.map Sum.inl id) h₂ * X (Sum.inl (Sum.inr α₀))) := fun α₀ =>
    below (γ ⊕ (Fin Φ.s → Fin (e + 1))) _ _ (ideal_membership_encoding exchange hs T
      (fun L _ _ v' hI' kernel_nonzero => third_component L v' (fun f hf => hI' f ((hI f).mp hf)) kernel_nonzero) α₀)
  choose h_weighted_monom h_monomial_fn using weighted_monomial_function
  refine ⟨h₁ * h₂, fun hmem => ?_, ?_⟩
  · have := (hI _).mpr hmem
    rw [map_mul] at this
    exact mul_ne_zero hh₁ hh₂ this
  refine ⟨G₀ ∪ Finset.univ.biUnion h_weighted_monom, fun d hd => ?_⟩
  choose h_alpha_fn h_alpha h_log_height_bound_6 using fun α₀ => h_monomial_fn α₀ d hd
  have kernel_nonzero : (Finset.univ : Finset (Fin Φ.s → Fin (e + 1))).Nonempty := Finset.univ_nonempty
  have hη : 0 < Finset.univ.inf' kernel_nonzero h_alpha_fn := (Finset.lt_inf'_iff kernel_nonzero).mpr fun α₀ _ => h_alpha α₀
  obtain ⟨ρ₁, h_psi_prop_4, h_alg_extension_eq⟩ := hrel d hd _ hη
  have hρ : 0 < min ρ₁ (Finset.univ.inf' kernel_nonzero h_alpha_fn) := lt_min h_psi_prop_4 hη
  refine ⟨_, hρ, fun F _ _ hF z₀ c' hG hc hon h_zero_condition => ?_⟩
  have homogeneous_scaling_identity := covering_implies_positive hρ h_zero_condition
  obtain ⟨h_witness_44, h_second_component_14⟩ := hon
  rw [map_mul] at h_second_component_14
  have h_left_ne_zero := left_ne_zero_of_mul h_second_component_14
  have right_ne_zero := right_ne_zero_of_mul h_second_component_14
  obtain ⟨z, witness_exists_4, hz⟩ :=
    hspec F (Sum.elim c' fun i => z₀.val (𝒰.gen i)) (fun f hf => h_witness_44 f ((hI f).mp hf)) h_left_ne_zero
  have coeff_complex_height_bound : ∀ j, ht (z.val (c j)) ≤ ρ₁ * loc_scale P z₀ := by
    intro j
    have h_val_cj_eq_cprime : z.val (c j) = c' j := hz (Sum.inl j)
    rw [h_val_cj_eq_cprime]
    exact (hc j).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) homogeneous_scaling_identity.le)
  obtain ⟨H, hH, total_coeff_degree, hcoeff, h_coeff_degree_2⟩ := h_alg_extension_eq F hF z₀ z (fun g hg => hG g (Finset.mem_union_left _ hg)) witness_exists_4
    (fun i => hz (Sum.inr i)) coeff_complex_height_bound (condition_monotone_in_a hρ (min_le_left _ _) h_zero_condition)
  have hbound : ∀ m ∈ H.support, ∀ j, m j < e + 1 := fun m hm j =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf j hm).trans ((degreeOf_le_totalDegree H j).trans total_coeff_degree))
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hH
  let α₀ : Fin Φ.s → Fin (e + 1) := fun j => ⟨m j, hbound m (mem_support_iff.mpr hm) j⟩
  have hα₀ : fin_to_finsupp_exponent α₀ = m := by
    ext j
    simp [α₀]
  have h_inf_le_at_alpha : Finset.univ.inf' kernel_nonzero h_alpha_fn ≤ h_alpha_fn α₀ := Finset.inf'_le _ (Finset.mem_univ α₀)
  let c'' : γ ⊕ (Fin Φ.s → Fin (e + 1)) → F := Sum.elim c' fun α => H.coeff (fin_to_finsupp_exponent α)
  refine h_log_height_bound_6 α₀ F hF z₀ c''
    (fun g hg => hG g (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨α₀, Finset.mem_univ _, hg⟩))) ?_ ⟨?_, ?_⟩
    (condition_monotone_in_a hρ ((min_le_right _ _).trans h_inf_le_at_alpha) h_zero_condition)
  · rintro (j | α)
    · exact (hc j).trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans h_inf_le_at_alpha) homogeneous_scaling_identity.le)
    · exact (hcoeff _).trans (mul_le_mul_of_nonneg_right h_inf_le_at_alpha homogeneous_scaling_identity.le)
  ·
    have hypothesis_z : (fun i => z.val (Φ.T i)) = fun j => z₀.val (𝒰.gen (T j)) := by
      funext j
      rw [hT]
      exact hz (Sum.inr (T j))
    rw [hypothesis_z, eval_eq'] at h_coeff_degree_2
    have hsupp : H.support ⊆ Finset.univ.image (fin_to_finsupp_exponent : (Fin Φ.s → Fin (e + 1)) → Fin Φ.s →₀ ℕ) := by
      intro m hm
      refine Finset.mem_image.mpr ⟨fun j => ⟨m j, hbound m hm j⟩, Finset.mem_univ _, ?_⟩
      ext j
      simp
    rw [Finset.sum_subset hsupp (fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_image (fun a _ b _ hab => to_finsupp_injective hab)] at h_coeff_degree_2
    have existence_of_differentiable_determinant_function : I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {multivariate_encoding_polynomial (γ := γ) e T} ≤
        RingHom.ker (aeval (Sum.elim c'' fun i => z₀.val (𝒰.gen i))) := by
      refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => ?_) (Ideal.span_le.mpr ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, aeval_rename, sum_elim_map_inl_id]
        exact h_witness_44 f hf
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, multivariate_encoding_polynomial_aeval]
        simpa [c''] using h_coeff_degree_2
    exact fun f hf => existence_of_differentiable_determinant_function hf
  · rw [map_mul, aeval_rename, sum_elim_map_inl_id, aeval_X]
    refine mul_ne_zero right_ne_zero ?_
    show H.coeff (fin_to_finsupp_exponent α₀) ≠ 0
    rw [hα₀]
    exact hm

end bounded_height_framework.V.height_bound_algebraic_independence
