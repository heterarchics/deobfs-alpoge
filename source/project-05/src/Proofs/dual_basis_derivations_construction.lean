module
public import Proofs.derivation_height_nonvanishing
public import Proofs.transcendence_derivation
public import Proofs.aeval_option_substitution
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem integer_approximation {τ K : Type} [CommRing K] (y : τ → K) (c : ℤ) (hc : c.natAbs ≤ 2) :
    bounded_dependence_with_constant 2 y (c : K) := by
  refine ⟨X none - C c, fun h => ?_, (poly_variable_degree_bound _).sub_2 (size_bound_constant c (by simpa using hc)), by simp⟩
  have := congrArg (eval fun _ => c + 1) h
  simp at this

private theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {σ K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) (w : σ → K)
    (hw : ∀ i, w i ∈ F) (P : MvPolynomial σ ℤ) : aeval w P ∈ F := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem exists_wronskian_pair_injective {G : ℕ → ℕ} (hG : size_bound_class.non_indep_bounded_is_small G) (hG' : good_function_structure_probabilistic_independence_bounds G) {κ τ Ω₁ : Type} [Fintype κ]
    [Fintype τ] [Field Ω₁] [CharZero Ω₁] (u : κ → Ω₁) {y : τ → Ω₁} (hy : AlgebraicIndependent ℚ y) {m : ℕ}
    (hcard : Fintype.card κ + Fintype.card τ ≤ m) (hsize : ∀ j, bounded_dependence_with_constant m y (u j)) :
    ∃ T₀ : Finset κ, AlgebraicIndependent ℚ (fun t : T₀ => u t) ∧
      (∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j)) ∧
      ∀ j, bounded_dependence_with_constant (G m) (fun t : T₀ => u t) (u j) := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset κ => AlgebraicIndepOn ℚ u (T : Set κ))
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hTi : AlgebraicIndepOn ℚ u (T : Set κ) := (Finset.mem_filter.1 hT).2
  have halg : ∀ j ∉ T, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun t : T => u t)) (u j) := by
    intro j hj
    by_contra pred_trace
    have h_algebraic_indep : AlgebraicIndepOn ℚ u (insert j (T : Set κ)) := hTi.insert (by rwa [Set.image_eq_range])
    have := hmax (insert j T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h_algebraic_indep⟩)
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  refine ⟨T, hTi, fun j => ?_, fun j => ?_⟩
  · by_cases hj : j ∈ T
    · exact isAlgebraic_algebraMap
        (⟨u j, IntermediateField.subset_adjoin ℚ _ ⟨⟨j, hj⟩, rfl⟩⟩ :
          IntermediateField.adjoin ℚ (Set.range fun t : T => u t))
    · exact (halg j hj).tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
  · by_cases hj : j ∈ T
    · refine ⟨X none - X (some ⟨j, hj⟩), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp⟩
      exact ((poly_variable_degree_bound _).sub_2 (poly_variable_degree_bound _)).mono (hG'.grows_at_least_b_plus_two m |>.trans' (by omega))
    · refine hG { K := Ω₁, τ := τ, y := y, indep := hy } m (Option T) _
        ⟨show Fintype.card τ ≤ m by omega, ?_, fun o => ?_⟩ fun hind => ?_
      · have h2 : T ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ T, fun h => hj (h ▸ Finset.mem_univ j)⟩
        have := Finset.card_lt_card h2
        rw [Finset.card_univ] at this
        simp only [Fintype.card_option, Fintype.card_coe]
        omega
      · rcases o with _ | t
        · exact hsize j
        · exact hsize t
      · exact (AlgebraicIndependent.option_iff.1 hind).2 (halg j hj)

private theorem exists_map_global (S : number_field_setup) {κ Ω₁ : Type} [DecidableEq κ] [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (hind : AlgebraicIndependent ℚ (fun t : T₀ => u t)) (t : T₀) :
    ∃ D : Derivation S.E Ω₁ Ω₁, (∀ t' : T₀, D (u t') = if t = t' then 1 else 0) ∧ ∀ x ∈ gen u, D x ∈ gen u := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hF : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have h_alg_indep_10 : AlgebraicIndependent ℚ (fun t : T₀ => (⟨u t, hF t⟩ : gen u)) :=
    AlgebraicIndependent.of_comp (gen u).val hind
  obtain ⟨D₀, h_eventually_2⟩ := derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (K := gen u) h_alg_indep_10
    fun t' => if t = t' then (1 : gen u) else 0
  obtain ⟨D, hD⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := Ω₁) D₀
  have hE : ∀ e : S.E, D (algebraMap S.E Ω₁ e) = 0 := fun e =>
    derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure D (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  obtain ⟨v, boolean_component_weight⟩ := derivation_extension_and_kernel_structure.exists_over_prime D hE
  refine ⟨v, fun t' => ?_, fun x hx => ?_⟩
  · rw [boolean_component_weight]
    have h := hD ⟨u t', hF t'⟩
    rw [h_eventually_2] at h
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    split_ifs <;> simp
  · rw [boolean_component_weight]
    have h := hD ⟨x, hx⟩
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    exact (D₀ _).2

private theorem sum_derivation_apply {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} (s : Finset ι)
    (c : ι → A) (D : ι → Derivation R A A) (x : A) : (∑ t ∈ s, c t • D t) x = ∑ t ∈ s, c t * D t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem derivation_expansion_dual_basis (S : number_field_setup) {κ Ω₁ : Type} [DecidableEq κ] [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (halg : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j))
    (approximation_admissibility : T₀ → Derivation S.E Ω₁ Ω₁) (h_diff_det : ∀ t t' : T₀, approximation_admissibility t (u t') = if t = t' then 1 else 0)
    (D : Derivation S.E Ω₁ Ω₁) (j : κ) : D (u j) = ∑ t : T₀, D (u t) * approximation_admissibility t (u j) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h := derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure ((D - ∑ t : T₀, D (u t) • approximation_admissibility t).restrictScalars ℚ)
    (S := Set.range fun t : T₀ => u t) ?_ (halg j)
  · rw [Derivation.coe_restrictScalars, Derivation.sub_apply, sum_derivation_apply, sub_eq_zero] at h
    exact h
  · rintro _ ⟨t', rfl⟩
    rw [Derivation.coe_restrictScalars, Derivation.sub_apply, sum_derivation_apply, sub_eq_zero]
    simp [h_diff_det]

private theorem exists_bounded_polynomial_representation (S : number_field_setup) {g : ℕ} {θ : S.k} (hc : ∀ a b l, field_extension_data g θ (S.ω.c a b l))
    (hr : S.r + 1 ≤ g) (h_remainder_13 : S.ω.g ≤ g) {κ Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] (u : κ → Ω₁) (kappa_elem : κ)
    (j_le_theta : u kappa_elem = algebraMap S.k Ω₁ θ) {p : ℕ} (index_map_3 : Fin p → Fin S.ω.g → κ) (o : Fin (S.r + 1))
    (sl : Fin (S.r + 1) → κ) (b : Fin p) :
    ∃ P : MvPolynomial (κ ⊕ κ) ℤ, bounded_height_number_field_structure (3 * g + 3) P ∧ ∀ d : κ → Ω₁,
      ∑ a, u (index_map_3 b a) * ∑ l, aeval (fun l => u (sl l)) (S.ω.c a o l) * d (sl l) = aeval (Sum.elim u d) P := by
  classical
  choose q hq h_approx_2 using hc
  let f : Option (Fin (S.r + 1)) → κ ⊕ κ := fun o' => o'.elim (Sum.inl kappa_elem) fun l => Sum.inl (sl l)
  refine ⟨∑ a, X (Sum.inl (index_map_3 b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)), ?_, fun d => ?_⟩
  · have h1 : ∀ a, bounded_height_number_field_structure (1 + (g + 1 + (S.r + 1)))
        (X (Sum.inl (index_map_3 b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)) : MvPolynomial (κ ⊕ κ) ℤ) := by
      intro a
      have := bounded_height_number_field_structure.finsum_x Finset.univ (fun l => rename f (q a o l) * X (Sum.inr (sl l)))
        fun l _ => ((hq a o l).rename f).mul (poly_variable_degree_bound _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact (poly_variable_degree_bound _).mul this
    have := bounded_height_number_field_structure.finsum_x Finset.univ _ fun a _ => h1 a
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.mono (by omega)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [← h_approx_2 a o l, derivations_and_power_series_independence.aeval_option_elimination θ (q a o l) (Sum.elim u d ∘ f) (by simp [f, j_le_theta])]
    rfl

theorem main_construction_with_dual_basis_and_polynomials {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (S : number_field_setup) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {κ τ : Type} [Fintype κ] [Fintype τ] (u : κ → Ω₁) (y : τ → Ω₁)
    (hy : AlgebraicIndependent ℚ y) (m : ℕ) (hgm : g ≤ m) (hcard : Fintype.card κ + Fintype.card τ ≤ m)
    (hsize : ∀ j, bounded_dependence_with_constant m y (u j)) (kappa_elem : κ) (j_le_theta : u kappa_elem = algebraMap S.k Ω₁ θ) {n p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (index_map_3 : Fin p → Fin S.ω.g → κ)
    (h_u_algebra_map : ∀ b a, u (index_map_3 b a) = algebraMap S.E Ω₁ (lam b a)) (o : Fin (S.r + 1))
    (tree_truncation_data : Fin n → S.G.pointed_stalk_hom Ω₁) (build_triple : Fin n → Fin (S.r + 1) → κ)
    (h_bound_41 : ∀ i, (tree_truncation_data i).compatibility_condition_extension_data_boundedness fun l => u (build_triple i l)) (ho : ∀ i, S.ω.base_point_condition o fun l => u (build_triple i l)) :
    ∃ (q : ℕ) (e : Fin q → Fin n × Fin p → Ω₁) (h_partition_block : Fin q → Fin n × Fin p),
      (∀ t, e t ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.derivation_component D (tree_truncation_data ib.1) a)) ∧
      (∀ t t', e t (h_partition_block t') = if t = t' then 1 else 0) ∧
      (∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.derivation_component D (tree_truncation_data ib.1) a), v = ∑ t, v (h_partition_block t) • e t) ∧
      ∀ t ib, ∃ A B : MvPolynomial κ ℤ, bounded_height_number_field_structure (G^[20] m) A ∧ bounded_height_number_field_structure (G^[20] m) B ∧ aeval u B ≠ 0 ∧
        aeval u B * e t ib = aeval u A := by
  classical
  obtain ⟨-, h_intro_var_38, h_intro_ctx, -, h_extra_param, -, -, h_theta_transform, -⟩ := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨T₀, hind, halg, log_height_upper_bound_height_bounds_and_monotonicity⟩ := exists_wronskian_pair_injective h_intro_ctx hG u hy hcard hsize
  choose approximation_admissibility h_diff_det h_global_map_2 using exists_map_global S u hind
  have hT₀ : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by omega)
  let B : alg_indep_data_algebraic_independence_bounding := { K := Ω₁, τ := T₀, y := fun t : T₀ => u t, indep := hind }
  set vec : Derivation S.E Ω₁ Ω₁ → Fin n × Fin p → Ω₁ :=
    fun D ib => ∑ a, lam ib.2 a • S.derivation_component D (tree_truncation_data ib.1) a
  have h_p_divides : ∀ D ib, vec D ib = ∑ a, u (index_map_3 ib.2 a) *
      ∑ l, aeval (fun l => u (build_triple ib.1 l)) (S.ω.c a o l) * D (u (build_triple ib.1 l)) := by
    intro D ib
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [transcendence_derivation_height.adjoin_derivation_lift.p_omega_derivation_identity S (h_bound_41 ib.1) (ho ib.1) D a, Algebra.smul_def, h_u_algebra_map]
    rfl
  have derivation_comb_zero : ∀ D, vec D = ∑ t : T₀, D (u t) • vec (approximation_admissibility t) := by
    intro D
    funext ib
    rw [Finset.sum_apply, h_p_divides]
    simp only [Pi.smul_apply, smul_eq_mul, h_p_divides]
    calc ∑ a, u (index_map_3 ib.2 a) * ∑ l, aeval (fun l => u (build_triple ib.1 l)) (S.ω.c a o l) * D (u (build_triple ib.1 l))
        = ∑ a, u (index_map_3 ib.2 a) * ∑ l, aeval (fun l => u (build_triple ib.1 l)) (S.ω.c a o l) *
            ∑ t : T₀, D (u t) * approximation_admissibility t (u (build_triple ib.1 l)) := by
          refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
          rw [derivation_expansion_dual_basis S u halg approximation_admissibility h_diff_det D]
      _ = _ := by
          simp only [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_deformation : Submodule.span Ω₁ (Set.range vec) = Submodule.span Ω₁ (Set.range fun t : T₀ => vec (approximation_admissibility t)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.range_subset_iff.2 fun t => ⟨approximation_admissibility t, rfl⟩))
    rintro _ ⟨D, rfl⟩
    rw [derivation_comb_zero D]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have h_one_le_sz : ∀ j, bounded_dependence_with_constant (G (G m)) B.y (u j) := fun j => (log_height_upper_bound_height_bounds_and_monotonicity j).mono (hG.lower_tail_sup _).le
  have bounded_dependence_witness : ∀ (t : T₀) j, bounded_dependence_with_constant (G (G m)) B.y (approximation_admissibility t (u j)) := by
    intro t j
    refine h_theta_transform B (G m) ((approximation_admissibility t).restrictScalars ℚ) (u j) ⟨hT₀.trans (hG.le_iterate_self 1 m), hT₀.trans (hG.le_iterate_self 1 m),
      fun s => ?_⟩ (log_height_upper_bound_height_bounds_and_monotonicity j)
    have h2 : 2 ≤ G m := (hG.grows_at_least_b_plus_two m).trans' (by omega)
    change bounded_dependence_with_constant (G m) B.y (approximation_admissibility t (u s))
    rw [h_diff_det]
    split_ifs
    · exact (by simpa using integer_approximation B.y 1 (by norm_num) : bounded_dependence_with_constant 2 B.y (1 : Ω₁)).mono h2
    · exact (by simpa using integer_approximation B.y 0 (by norm_num) : bounded_dependence_with_constant 2 B.y (0 : Ω₁)).mono h2
  have hW : ∀ (t : T₀) ib, vec (approximation_admissibility t) ib ∈ gen u ∧ bounded_dependence_with_constant (G^[3] m) B.y (vec (approximation_admissibility t) ib) := by
    intro t ib
    obtain ⟨P, hP, hPe⟩ := exists_bounded_polynomial_representation S hD.2.2.2.2.2.2.2 hD.2.2.2.1 hD.2.2.2.2.2.1 u kappa_elem j_le_theta index_map_3 o
      (build_triple ib.1) ib.2
    have hx : vec (approximation_admissibility t) ib = aeval (Sum.elim u fun j => approximation_admissibility t (u j)) P := (h_p_divides (approximation_admissibility t) ib).trans (hPe fun j => approximation_admissibility t (u j))
    have hmem : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
    refine ⟨hx ▸ aeval_in_valuation_subring_mv_poly_coefficient_bounds _ _ (fun i => ?_) P, ?_⟩
    · rcases i with j | j
      · exact hmem j
      · exact h_global_map_2 t _ (hmem j)
    · have hPb : bounded_height_number_field_structure (G (G m)) P := hP.mono (by
        have h1 := hG.2 m
        have h2 : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : G m ≤ G (G m) := (hG.lower_tail_sup _).le
        nlinarith)
      rw [hx, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      refine (h_intro_var_38 B (G (G m)) (κ ⊕ κ)).1 (Sum.elim u fun j => approximation_admissibility t (u j)) _ (fun i => ?_) ⟨P, 1, hPb, one_is_approximable_at_every_degree _, by simp, by simp⟩
      rcases i with j | j
      · exact h_one_le_sz j
      · exact bounded_dependence_witness t j
  let e' : Fin (Fintype.card (Fin n × Fin p)) ≃ Fin n × Fin p := (Fintype.equivFin _).symm
  let W : T₀ → Fin (Fintype.card (Fin n × Fin p)) → Ω₁ := fun t k => vec (approximation_admissibility t) (e' k)
  obtain ⟨q, e, σ, he, hδ, homogeneous_submodule_as_span⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition (Submodule.span Ω₁ (Set.range W))
  obtain ⟨-, transcendence_linear_dependence_from_unique_derivation⟩ := transcendence_derivation_height.dual_basis_height_bound_transcendence_derivation_height hT.1 hG hind (m := G^[3] m) (gen u) W
    (hT₀.trans (hG.le_iterate_self 3 m)) (fun t k => hW t (e' k)) e σ he hδ homogeneous_submodule_as_span
  let admissible_degree_instances : (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) →ₗ[Ω₁] (Fin n × Fin p → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'.symm
  let subgroup_finite_index_condition : (Fin n × Fin p → Ω₁) →ₗ[Ω₁] (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'
  have span_map_eq : (Submodule.span Ω₁ (Set.range W)).map admissible_degree_instances = Submodule.span Ω₁ (Set.range vec) := by
    rw [h_deformation, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext t ib
    simp [admissible_degree_instances, W, LinearMap.funLeft_apply]
  have span_map_eq_2 : (Submodule.span Ω₁ (Set.range vec)).map subgroup_finite_index_condition = Submodule.span Ω₁ (Set.range W) := by
    rw [h_deformation, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨q, fun s => admissible_degree_instances (e s), fun s => e' (σ s), fun s => ?_, fun s s' => ?_, fun v boolean_component_weight => ?_, fun s ib => ?_⟩
  · rw [← span_map_eq]
    exact Submodule.mem_map_of_mem (he s)
  · simpa [admissible_degree_instances, LinearMap.funLeft_apply] using hδ s s'
  · have hv' : subgroup_finite_index_condition v ∈ Submodule.span Ω₁ (Set.range W) := span_map_eq_2 ▸ Submodule.mem_map_of_mem boolean_component_weight
    funext ib
    have := congrFun (homogeneous_submodule_as_span _ hv') (e'.symm ib)
    simpa [subgroup_finite_index_condition, admissible_degree_instances, LinearMap.funLeft_apply, Finset.sum_apply] using this
  · obtain ⟨hmem, hs⟩ := transcendence_linear_dependence_from_unique_derivation s (e'.symm ib)
    rw [← Function.iterate_add_apply] at hs
    obtain ⟨A, B', hA, hB, hB0, hAB⟩ := h_extra_param B (G^[3 + 3] m) κ u _
      ⟨hT₀.trans (hG.le_iterate_self _ m), (Nat.le_of_add_right_le hcard).trans (hG.le_iterate_self _ m),
        fun j => (log_height_upper_bound_height_bounds_and_monotonicity j).mono (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl)⟩ hs hmem
    have hb : G (G^[3 + 3] m) ≤ G^[20] m := by
      rw [← Function.iterate_succ_apply' G]
      exact hG.lift_iterate_monotone (by norm_num) le_rfl
    exact ⟨A, B', hA.mono hb, hB.mono hb, hB0, hAB⟩

end valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
