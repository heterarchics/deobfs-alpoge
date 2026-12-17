module
public import Proofs.derivation_height_nonvanishing
public import Proofs.algebraic_independence_approx

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace transfer_of_algebraic_relation

private theorem finsum_single_le_total {n : Type} (s : n →₀ ℕ) (l : n) : s l ≤ s.sum fun _ e => e := by
  by_cases h : l ∈ s.support
  · exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.1 h]

private theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {E n : Type} [CommSemiring E] [Fintype n] (P : MvPolynomial n E) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hd : P.totalDegree ≤ d) : Fintype.card P.support ≤ (d + 1) ^ g := by
  classical
  have hle : ∀ (s : P.support) (l : n), (s : n →₀ ℕ) l < d + 1 := fun s l =>
    Nat.lt_succ_of_le (((finsum_single_le_total _ l).trans (le_totalDegree s.2)).trans hd)
  have hinj : Function.Injective fun s : P.support => fun l : n =>
      (⟨(s : n →₀ ℕ) l, hle s l⟩ : Fin (d + 1)) :=
    fun s s' h => Subtype.ext (Finsupp.ext fun l => by simpa using congrArg Fin.val (congrFun h l))
  calc Fintype.card P.support ≤ Fintype.card (n → Fin (d + 1)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ Fintype.card n := by simp
    _ ≤ (d + 1) ^ g := Nat.pow_le_pow_right (by omega) hn

theorem degree_bound_aeval_2 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hR : size_bound_class.number_field_p_adic_transfer G) {E K τ : Type} [Field E] [Field K]
    [CharZero K] [Algebra E K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {d m : ℕ} (hm : m ≤ d)
    {V : Finset E} (hV : bounded_finset_derivation_height_main d V) (c : MvPolynomial (Fin m) E) (hc : c.totalDegree ≤ d)
    (c_in_span : ∀ α, c.coeff α ∈ V) (x : Fin m → K) (hx : ∀ l, bounded_dependence_with_constant d y (x l)) :
    bounded_dependence_with_constant (G^[5] d) y (aeval x c) := by
  classical
  let u : Fin m ⊕ V → K := Sum.elim x fun t => algebraMap E K t
  let A₀ : MvPolynomial (Fin m ⊕ V) ℤ :=
    ∑ α ∈ c.support, X (Sum.inr ⟨c.coeff α, c_in_span α⟩) * ∏ l, X (Sum.inl l) ^ α l
  have complex_sign_to_zmod2 : aeval u A₀ = aeval x c := by
    simp only [A₀, u, map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inr, Sum.elim_inl]
    rw [aeval_def, eval₂_eq']
  have log_height_bound : ∀ α ∈ c.support,
      bounded_height_number_field_structure (1 + m * d) (X (Sum.inr ⟨c.coeff α, c_in_span α⟩) * ∏ l, X (Sum.inl l) ^ α l : MvPolynomial (Fin m ⊕ V) ℤ) := by
    intro α hα
    have h := (poly_variable_degree_bound (σ := Fin m ⊕ V) (Sum.inr ⟨c.coeff α, c_in_span α⟩)).mul
      (bounded_height_number_field_structure.finset_prod_x (g := d) Finset.univ (fun l => (X (Sum.inl l) : MvPolynomial (Fin m ⊕ V) ℤ) ^ α l)
        fun l _ => (bounded_X_pow _ _).mono (((finsum_single_le_total _ l).trans (le_totalDegree hα)).trans hc))
    simpa using h
  have hA₀ : bounded_height_number_field_structure (1 + m * d + c.support.card) A₀ := bounded_height_number_field_structure.finsum_x _ _ log_height_bound
  have hsupp : c.support.card ≤ (d + 1) ^ m := by
    have := mv_poly_support_card_bound_height_and_support_cardinality_bounds c (g := m) (by simp) hc
    rwa [Fintype.card_coe] at this
  have h1 : d + 1 ≤ G^[1] d := by simpa using hG.lower_tail_sup d
  have h2 : m ≤ G^[1] d := hm.trans (hG.le_iterate_self 1 d)
  have h3 : (d + 1) ^ m ≤ G^[2] d := hG.two_pow_q_le_C h1 h2
  have h4 : m * d ≤ G^[2] d := hG.entropy_subadditive h2 (hG.le_iterate_self 1 d)
  have h5 : (d + 1) ^ m + m * d ≤ G^[3] d := hG.c_plus_8_le_C h3 h4
  have reduction_coordinate_height_dichotomy : 1 ≤ G^[3] d := by have := hG.iterate_growth_bound_growing_function_iteration_bounds 3 d; omega
  have z_sub_x_ne_zero : (d + 1) ^ m + m * d + 1 ≤ G^[4] d := hG.c_plus_8_le_C h5 reduction_coordinate_height_dichotomy
  have h7 : 1 + m * d + c.support.card ≤ G^[4] d := by omega
  have hu : ∀ i, bounded_dependence_with_constant (G^[4] d) y (u i) := by
    rintro (l | ⟨t, ht⟩)
    · exact (hx l).mono (hG.le_iterate_self 4 d)
    · obtain ⟨H, hH, hb, hz⟩ := hV.2 t ht
      refine ⟨rename (fun _ : Unit => (none : Option τ)) H, fun h => hH ?_,
        (hb.rename _).mono (hG.le_iterate_self 4 d), ?_⟩
      · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
      · rw [aeval_rename]
        have : ((fun o : Option τ => o.elim (u (Sum.inr ⟨t, ht⟩)) y) ∘ fun _ : Unit => (none : Option τ)) =
            algebraMap E K ∘ fun _ => t := rfl
        rw [this, aeval_algebraMap_apply, hz, map_zero]
  have hq : bounded_rational_expression (G^[4] d) u (aeval x c) :=
    ⟨A₀, 1, hA₀.mono h7, one_is_approximable_at_every_degree _, by simp, by rw [map_one, one_mul, complex_sign_to_zmod2]⟩
  rw [Function.iterate_succ_apply']
  exact (hR { K := K, τ := τ, y := y, indep := hy } (G^[4] d) (Fin m ⊕ V)).1 u _ hu hq

end transfer_of_algebraic_relation

open transfer_of_algebraic_relation in
theorem implication_to_derivation_height_main_9 : implication_to_derivation_height_main_6 := by
  intro G G' left_kernel_of_one_minus_eps hT hC S g K _ _ _ _ Ω _ _ _ _ P o ξ T hr hP ι _ W T' w hι hind hgen η y q b h_intro_52 fr_implies_property h_weight_bounded hbs frobenius_twisted_mem
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hR : size_bound_class.number_field_p_adic_transfer G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hg1 : 1 ≤ g := by omega
  obtain ⟨index_three, corollary_Q⟩ : ∃ index_three, aeval w (q index_three) ≠ 0 := by
    by_contra h
    push_neg at h
    exact fr_implies_property.ne_zero_of_equiv (by ext l; simpa using h l)
  have hqW : aeval W (q index_three) ≠ 0 := fun h => corollary_Q (hgen.1 _ h)
  have xi_ne_zero : ξ index_three ≠ 0 := gluing_data_structure_derivation_height_main.pointed_stalk_hom.structure_equivalence_under_substitution.ne_zero_of_equiv (E := S.E) frobenius_twisted_mem hP.2.1 fr_implies_property corollary_Q
  obtain ⟨index_map_2, neg_varpi_le_xi⟩ : ∃ index_map_2 : Fin (S.r + 1) → K, index_map_2 = (ξ index_three)⁻¹ • ξ := ⟨_, rfl⟩
  obtain ⟨η', eta_bound⟩ : ∃ η' : Fin (S.r + 1) → Ω, η' = fun l => (aeval W (q index_three))⁻¹ * aeval W (q l) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (S.r + 1) → S.E, y' = fun l => (aeval w (q index_three))⁻¹ * aeval w (q l) := ⟨_, rfl⟩
  have h_x_prime_2 : P.compatibility_condition_extension_data_boundedness index_map_2 := neg_varpi_le_xi ▸ hP.2.1.smul (inv_ne_zero xi_ne_zero)
  have compat_bounded_2 : η.compatibility_condition_extension_data_boundedness η' := by
    rw [eta_bound]
    exact h_intro_52.smul (inv_ne_zero hqW)
  have hyy' : y.compatibility_condition_extension_data_boundedness y' := by
    rw [hy']
    exact fr_implies_property.smul (inv_ne_zero corollary_Q)
  have hg_result : index_map_2 index_three = 1 := by rw [neg_varpi_le_xi, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ xi_ne_zero]
  have h_eta_bound_5 : η' index_three = 1 := by rw [eta_bound]; exact inv_mul_cancel₀ hqW
  have h_y_prime_exists : y' index_three = 1 := by rw [hy']; exact inv_mul_cancel₀ corollary_Q
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t := (S.alg_indep_over_E_iff_Q _).1 hP.2.2.1
  have h_last_component_24 : ∀ l, bounded_dependence_with_constant (G g) (fun t : T => ξ t) (index_map_2 l) := by
    intro l
    have := number_field_setup.ratio_of_growing_elements hR hyT ξ hP.2.2.2 (a := X l) (b := X index_three) ((poly_variable_degree_bound l).mono hg1)
      ((poly_variable_degree_bound index_three).mono hg1) (by simpa using xi_ne_zero)
    simpa [neg_varpi_le_xi, div_eq_inv_mul] using this
  have h_continuous_2 : Fintype.card T ≤ g := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T).trans (by simpa using hr)
  have hcard : Fintype.card (Fin (S.r + 1)) + Fintype.card T ≤ G g := by
    have := hG.c_plus_8_le_C (i := 0) (b := g) (x := Fintype.card (Fin (S.r + 1))) (y := Fintype.card T)
      (by simpa using hr) (by simpa using h_continuous_2)
    simpa using this
  obtain ⟨V, s, hV, -, h_degree_2, h_k_g_snd⟩ :=
    hC (G g) (Fin (S.r + 1)) T S.E K (fun t : T => ξ t) index_map_2 hcard hP.2.2.1 h_last_component_24
  have unique_derivation_implies_homogeneous_irreducibility : ∀ c ∈ s, aeval y' c = 0 :=
    (h_k_g_snd S.E y').2 ((gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing (E := S.E) h_x_prime_2 hyy' hg_result h_y_prime_exists).1 frobenius_twisted_mem)
  refine (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing (E := S.E) h_x_prime_2 compat_bounded_2 hg_result h_eta_bound_5).2 ((h_k_g_snd Ω η').1 fun c hc => ?_)
  have h_witness_92 : AlgebraicIndependent ℚ fun t : T' => W t := (S.alg_indep_over_E_iff_Q _).1 hind
  obtain ⟨u, -, select_local_pick_structure⟩ := h_weight_bounded.kernel_eq_image_pi_smul compat_bounded_2
  have unit_product_eq_one : u * b index_three = 1 := by
    have := congrFun select_local_pick_structure index_three
    rw [h_eta_bound_5, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have h_tower_growth_3 : b index_three ≠ 0 := right_ne_zero_of_mul_eq_one unit_product_eq_one
  have h_bounded_dependence_35 : ∀ l, bounded_dependence_with_constant (G^[2] g) (fun t : T' => W t) (η' l) := by
    intro l
    have := number_field_setup.ratio_of_growing_elements hR h_witness_92 b hbs (a := X l) (b := X index_three) ((poly_variable_degree_bound l).mono hg1)
      ((poly_variable_degree_bound index_three).mono hg1) (by simpa using h_tower_growth_3)
    rw [congrFun select_local_pick_structure l, Pi.smul_apply, smul_eq_mul, eq_inv_of_mul_eq_one_left unit_product_eq_one, ← div_eq_inv_mul]
    simpa using this.mono (hG.le_iterate_self 1 (G g))
  have hsize := degree_bound_aeval_2 hG hR h_witness_92 (d := G^[2] g) (hr.trans (hG.le_iterate_self 2 g))
    (V := V) hV c (h_degree_2 c hc).1 (h_degree_2 c hc).2 η' h_bounded_dependence_35
  have hle : G^[5] (G^[2] g) ≤ G' g := by
    rw [← Function.iterate_add_apply]
    exact (hG.iterate_le_bounded_iterate (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 99 g; omega)).trans (by simpa using left_kernel_of_one_minus_eps.2 g)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ {F : Type} [Field F] [Algebra S.E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (bind₁ (fun l => X none * rename some (q l)) c) =
        aeval (fun l => u * aeval v (q l)) c := by
    intro F _ _ v u
    have hf : (fun i => aeval (fun o : Option ι => o.elim u v) (X none * rename some (q i))) =
        fun l => u * aeval v (q l) := by
      funext l
      rw [map_mul, aeval_X, aeval_rename]
      rfl
    rw [aeval_bind₁, hf]
  by_contra h0
  have key := nonvanishing_via_algebraic_independence (E := S.E) (hgen.1.invert_evaluation (q index_three) corollary_Q)
    (fun t : T' => some (t : ι)) hind (hgen.mono hle).2 (bind₁ (fun l => X none * rename some (q l)) c)
    (by rw [homogeneous_form_eval_diophantine_approximation_main_2, ← eta_bound]; exact hsize) (by rw [homogeneous_form_eval_diophantine_approximation_main_2, ← eta_bound]; exact h0)
  exact key (by rw [homogeneous_form_eval_diophantine_approximation_main_2, ← hy']; exact unique_derivation_implies_homogeneous_irreducibility c hc)

end valuation_height_bounds_4.derivation_height_main
