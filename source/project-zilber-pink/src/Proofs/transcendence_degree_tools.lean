import Mathlib
import Proofs.germ_transcendence_foundation
import Proofs.cross_product_omega_span
import Proofs.matrix_content_modular_forms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.Z.transcendence_degree_tools

open abc_analytic_foundation (j_related_by_hecke j_invariant_of_algebraic_tau algebraic_closure_Q_in_C)

noncomputable section

abbrev intermediate_field_algebra_instance (K0 : IntermediateField ℚ ℂ) : Algebra K0 (germ_abbrev ℂ) :=
  (complex_germ_coe.comp (algebraMap K0 ℂ)).toAlgebra

theorem closure_eq_algebraic_closure (K0 : IntermediateField ℚ ℂ) (s : Set (germ_abbrev ℂ)) :
    germ_transcendence_degree_germ_foundation K0 s = @ideal_geometry_conjectures.rank_in_subset K0 (germ_abbrev ℂ) _ _ (intermediate_field_algebra_instance K0) s := rfl

theorem aeval_compatibility {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    @MvPolynomial.aeval K0 (germ_abbrev ℂ) (Fin n) _ _ (intermediate_field_algebra_instance K0) (sequence_to_germ_tuple x) F =
      ((fun m => MvPolynomial.aeval (x m) F : ℕ → ℂ) : germ_abbrev ℂ) := by
  letI : Algebra K0 (germ_abbrev ℂ) := intermediate_field_algebra_instance K0
  induction F using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]; rfl

theorem seq_zero_iff_eventually_zero_fraction_ring_meromorphic (f : ℕ → ℂ) : ((f : germ_abbrev ℂ) = 0) ↔ ∀ᶠ m in hyp, f m = 0 :=
  Filter.Germ.coe_eq

theorem algebraic_dependence_preserves_closure (h_aeval_invariance_3 : ideal_geometry_conjectures.S.transcendence_degree_aeval_invariance) {n : ℕ} (K0 : IntermediateField ℚ ℂ)
    (x y : ℕ → Fin n → ℂ) (h : germ_vanishing_ideal K0 x = germ_vanishing_ideal K0 y) :
    germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x)) = germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple y)) := by
  rw [closure_eq_algebraic_closure, closure_eq_algebraic_closure]
  letI : Algebra K0 (germ_abbrev ℂ) := intermediate_field_algebra_instance K0
  have hxy : ∀ p : MvPolynomial (Fin n) K0,
      MvPolynomial.aeval (sequence_to_germ_tuple x) p = 0 ↔ MvPolynomial.aeval (sequence_to_germ_tuple y) p = 0 := by
    intro p
    rw [aeval_compatibility, aeval_compatibility, seq_zero_iff_eventually_zero_fraction_ring_meromorphic, seq_zero_iff_eventually_zero_fraction_ring_meromorphic]
    exact Set.ext_iff.1 h p
  have := h_aeval_invariance_3 K0 (germ_abbrev ℂ) (germ_abbrev ℂ) (Fin n) (sequence_to_germ_tuple x) (sequence_to_germ_tuple y) hxy Set.univ
  rwa [Set.image_univ, Set.image_univ] at this

theorem ev_const {β : Type} [Finite β] (f : ℕ → β) : ∃ b, ∀ᶠ m in hyp, f m = b := by
  by_contra h
  have h' : ∀ b, ∀ᶠ m in hyp, f m ≠ b := fun b =>
    (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (fun hb => h ⟨b, hb⟩)
  obtain ⟨m, hm⟩ := (Filter.eventually_all.2 h').exists
  exact hm (f m) rfl

theorem adjoin_finset_countable {F : Type} [Field F] [Algebra F ℂ] [Countable F] (S : Set ℂ)
    (hS : S.Countable) : Countable (IntermediateField.adjoin F S) := by
  have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap F ℂ) ∪ S)
  have h2 : Cardinal.mk ↥(Set.range (algebraMap F ℂ) ∪ S) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 ((Set.countable_range _).union hS).to_subtype
  have h3 := Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  exact h3

theorem trans_gen_dim_inequality {C C' F : Type} [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F]
    [Algebra C F] [IsScalarTower C C' F] (A B : Set F)
    (hB : AlgebraicIndependent C ((↑) : B → F)) (hBA : B ⊆ A)
    (log_height_bound_10 : B ⊆ Set.range (algebraMap C' F)) :
    ideal_geometry_conjectures.rank_in_subset C' A + B.encard ≤ ideal_geometry_conjectures.rank_in_subset C A := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (AlgebraicIndependent.matroid C' F).exists_isBasis' A
  have hJi : AlgebraicIndependent C' ((↑) : J → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp left_kernel_of_one_minus_eps.indep
  have hU := hB.sumElim_of_tower (by rw [Subtype.range_coe]; exact log_height_bound_10) hJi
  have hrange : Set.range (Sum.elim ((↑) : J → F) ((↑) : B → F)) = J ∪ B := by
    rw [Set.Sum.elim_range, Subtype.range_coe, Subtype.range_coe]
  have hdisj : Disjoint J B := by
    rw [Set.disjoint_left]
    intro z hzJ h_indexed_eq
    exact Sum.inl_ne_inr (hU.injective (show Sum.elim ((↑) : J → F) ((↑) : B → F)
      (Sum.inl ⟨z, hzJ⟩) = Sum.elim ((↑) : J → F) ((↑) : B → F) (Sum.inr ⟨z, h_indexed_eq⟩) from rfl))
  have hind : (AlgebraicIndependent.matroid C F).Indep (J ∪ B) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hU.to_subtype_range' hrange
  have h1 := hind.encard_le_eRk_of_subset (Set.union_subset left_kernel_of_one_minus_eps.subset hBA)
  rw [Set.encard_union_eq hdisj, left_kernel_of_one_minus_eps.encard_eq_eRk] at h1
  exact h1

theorem zero_trans_degree_implies_algebraic {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F)
    (h : ideal_geometry_conjectures.rank_in_subset C A = 0) (a : F) (ha : a ∈ A) : IsAlgebraic C a := by
  by_contra hna
  have hind : (AlgebraicIndependent.matroid C F).Indep {a} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact algebraicIndependent_unique_type_iff.mpr hna
  have h1 := hind.encard_le_eRk_of_subset (Set.singleton_subset_iff.2 ha)
  rw [Set.encard_singleton] at h1
  have h2 : (1 : ℕ∞) ≤ 0 := h1.trans h.le
  exact absurd h2 (by norm_num)

theorem trans_degree_image_le_self (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    ideal_geometry_conjectures.rank_in_subset K0 (σ '' s) ≤ ideal_geometry_conjectures.rank_in_subset K0 s := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (AlgebraicIndependent.matroid K0 ℂ).exists_isBasis' (σ '' s)
  have j_plus_one_le : σ '' (s ∩ σ ⁻¹' J) = J := by
    ext z
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, hy, rfl⟩ := left_kernel_of_one_minus_eps.subset hz
      exact ⟨y, ⟨hy, hz⟩, rfl⟩
  have hJi : AlgebraicIndependent K0 ((↑) : J → ℂ) :=
    AlgebraicIndependent.matroid_indep_iff.mp left_kernel_of_one_minus_eps.indep
  rw [← j_plus_one_le] at hJi
  have h1 : AlgebraicIndependent K0 (fun y : ↥(s ∩ σ ⁻¹' J) => σ (y : ℂ)) :=
    (algebraicIndependent_image hinj.injOn).2 hJi
  have h2 : AlgebraicIndependent K0 ((↑) : ↥(s ∩ σ ⁻¹' J) → ℂ) :=
    AlgebraicIndependent.of_comp σ h1
  have h3 : (AlgebraicIndependent.matroid K0 ℂ).Indep (s ∩ σ ⁻¹' J) :=
    AlgebraicIndependent.matroid_indep_iff.mpr h2
  show (AlgebraicIndependent.matroid K0 ℂ).eRk (σ '' s) ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk s
  rw [← left_kernel_of_one_minus_eps.encard_eq_eRk, ← j_plus_one_le, hinj.encard_image]
  exact h3.encard_le_eRk_of_subset Set.inter_subset_left

theorem matroid_basis_implies_alg_indep {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    AlgebraicIndependent K0 (fun i : I => y i) := by
  have h := hb.indep
  rw [Matroid.comap_indep_iff] at h
  exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)

theorem matroid_basis_encard_eq_range_trans_degree {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    ideal_geometry_conjectures.rank_in_subset K0 (Set.range y) = I.encard := by
  rw [hb.encard_eq_eRk, Matroid.eRk_comap, Set.image_univ]
  rfl

theorem exists_gamma_property (implication_chain_10 : lie_element_determined_by_data) (h_countable_embedding_split : poly_consequence) (K0 : IntermediateField ℚ ℂ) [Countable K0]
    {n : ℕ} (y : Fin n → ℂ) (I : Set (Fin n)) (hI : AlgebraicIndependent K0 (fun i : I => y i))
    (t : I → ℂ) (ht : AlgebraicIndependent K0 t) :
    ∃ σ : ℂ →ₐ[K0] ℂ, ∀ i : I, σ (y i) = t i := by
  let L : IntermediateField K0 ℂ := IntermediateField.adjoin K0 (y '' I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let b : Fin (Nat.card I) → L := fun j =>
    ⟨y (e.symm j), IntermediateField.subset_adjoin K0 _ ⟨_, (e.symm j).2, rfl⟩⟩
  have hb : AlgebraicIndependent K0 b :=
    AlgebraicIndependent.of_comp L.val (hI.comp e.symm e.symm.injective)
  have hrange : L.val '' Set.range b = y '' I := by
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨e.symm j, (e.symm j).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨b (e ⟨i, hi⟩), ⟨_, rfl⟩, ?_⟩
      show y ((e.symm (e ⟨i, hi⟩)) : Fin n) = y i
      rw [Equiv.symm_apply_apply]
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K0 (Set.range b)) L := by
    constructor
    intro a
    have ha : (a : ℂ) ∈ (IntermediateField.adjoin K0 (Set.range b)).map L.val := by
      rw [IntermediateField.adjoin_map, hrange]
      exact a.2
    obtain ⟨c, hc, hca⟩ := ha
    have h_bound_63 : c = a := Subtype.ext hca
    rw [← h_bound_63]
    exact isAlgebraic_algebraMap (⟨c, hc⟩ : IntermediateField.adjoin K0 (Set.range b))
  have hL : Countable L := by
    have h := adjoin_finset_countable (F := K0) (y '' I) ((Set.toFinite _).image y).countable
    exact h
  obtain ⟨ι, hι⟩ := implication_chain_10 K0 L (Nat.card I) b hb halg (t ∘ e.symm) (ht.comp e.symm e.symm.injective)
  obtain ⟨σ, -, hσ, -⟩ := h_countable_embedding_split K0 L hL ι
  let σ' : ℂ →ₐ[K0] ℂ :=
    { σ with
      commutes' := fun c => by
        have h1 := hσ (algebraMap K0 L c)
        rw [ι.commutes] at h1
        exact h1 }
  refine ⟨σ', fun i => ?_⟩
  have h2 := hσ (b (e i))
  rw [hι (e i)] at h2
  have h3 : ((b (e i) : L) : ℂ) = y i := by
    show y ((e.symm (e i)) : Fin n) = y i
    rw [Equiv.symm_apply_apply]
  rw [h3] at h2
  show σ (y i) = t i
  rw [h2]
  show t (e.symm (e i)) = t i
  rw [Equiv.symm_apply_apply]

theorem main_result_transcendence (h_aeval_invariance_3 : ideal_geometry_conjectures.S.transcendence_degree_aeval_invariance) (valuation_subring_integrality_8 : countable_field_transcendence_bound) (implication_chain_10 : lie_element_determined_by_data) (h_countable_embedding_split : poly_consequence) (h_endomorphism_invariance : endomorphism_invariance_of_asymptotic_condition) : adjoin_range_T := by
  intro n hAlg K0 hFG x r w hC
  obtain ⟨S, hS⟩ := hFG
  have h_is_compact : Countable K0 := by
    rw [← hS]
    exact adjoin_finset_countable _ S.countable_toSet
  have scaled_transcendence_basis : ∀ m, ∃ I : Set (Fin n),
      ((AlgebraicIndependent.matroid K0 ℂ).comap (x m)).IsBasis' I Set.univ :=
    fun m => Matroid.exists_isBasis' _ _
  choose bas scaled_transcendence_basis using scaled_transcendence_basis
  obtain ⟨I, hI⟩ := ev_const bas
  obtain ⟨tt, h_norm_sq_nonneg⟩ := valuation_subring_integrality_8 K0 h_is_compact (Nat.card I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let t : I → ℂ := tt ∘ e
  have ht : AlgebraicIndependent K0 t := h_norm_sq_nonneg.comp e e.injective
  have homogeneous_component_preserved_under_move : ∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, bas m = I → ∀ i : I, σ (x m i) = t i := by
    intro m
    by_cases hm : bas m = I
    · have hb := scaled_transcendence_basis m
      rw [hm] at hb
      obtain ⟨σ, hσ⟩ := exists_gamma_property implication_chain_10 h_countable_embedding_split K0 (x m) I (matroid_basis_implies_alg_indep hb) t ht
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨AlgHom.id K0 ℂ, fun h => absurd h hm⟩
  choose σ hσ using homogeneous_component_preserved_under_move
  obtain ⟨hC', fiber_product_construction⟩ := h_endomorphism_invariance n K0 x r w σ
  have hC'' := hC' hC
  let x' : ℕ → Fin n → ℂ := fun m i => σ m (x m i)
  let h_witness_5 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((S : Set ℂ) ∪ Set.range t)
  have hle : K0 ≤ h_witness_5 := by
    rw [← hS]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have fg_instance : h_witness_5.FG := by
    refine ⟨S ∪ (Set.finite_range t).toFinset, ?_⟩
    simp only [h_witness_5, Finset.coe_union, Set.Finite.coe_toFinset]
  letI : Algebra K0 h_witness_5 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower K0 h_witness_5 ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h_in_subfield_gen : ∀ i : I, t i ∈ h_witness_5 := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have weighted_sum_bound_sieve_approximation_implications : Set.range t ⊆ Set.range (algebraMap h_witness_5 ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, h_in_subfield_gen i⟩, rfl⟩
  have hBt : AlgebraicIndependent K0 ((↑) : Set.range t → ℂ) := ht.to_subtype_range
  have tau_injective_at_zero : Function.Injective t := ht.injective
  have range_t_encard_eq : (Set.range t).encard = I.encard := by
    rw [← Set.image_univ, tau_injective_at_zero.encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  have hIfin : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
  have halg : ∀ᶠ m in hyp, ∀ i, IsAlgebraic h_witness_5 (x' m i) := by
    filter_upwards [hI] with m hm
    intro i
    apply zero_trans_degree_implies_algebraic (Set.range (x' m)) _ _ ⟨i, rfl⟩
    have hsub : Set.range t ⊆ Set.range (x' m) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨j, hσ m hm j⟩
    have h1 := trans_gen_dim_inequality (C := K0) (C' := h_witness_5) (Set.range (x' m)) (Set.range t) hBt hsub weighted_sum_bound_sieve_approximation_implications
    have hb := scaled_transcendence_basis m
    rw [hm] at hb
    have h2 : ideal_geometry_conjectures.rank_in_subset K0 (Set.range (x' m)) ≤ I.encard := by
      have hr : Set.range (x' m) = σ m '' Set.range (x m) := (Set.range_comp _ _)
      rw [hr, ← matroid_basis_encard_eq_range_trans_degree hb]
      exact trans_degree_image_le_self K0 (σ m) _
    rw [range_t_encard_eq] at h1
    have h3 := h1.trans h2
    generalize ideal_geometry_conjectures.rank_in_subset h_witness_5 (Set.range (x' m)) = a at h3 ⊢
    generalize I.encard = k at h3 hIfin
    induction a using ENat.recTopCoe with
    | top => rw [top_add] at h3; exact (hIfin (top_le_iff.1 h3)).elim
    | coe a =>
      induction k using ENat.recTopCoe with
      | top => exact absurd rfl hIfin
      | coe k =>
        norm_cast at h3 ⊢
        omega
  have h_integral_closure_prop : asymptotic_independence_condition h_witness_5 x' r 0 :=
    ⟨by filter_upwards [hC''.1] with m hm; exact ⟨hm.1, by simp⟩, hC''.2⟩
  have log_bound_2 := hAlg h_witness_5 fg_instance x' r h_integral_closure_prop halg
  have hrk := algebraic_dependence_preserves_closure h_aeval_invariance_3 K0 x' x fiber_product_construction
  rw [← hrk]
  rw [closure_eq_algebraic_closure] at log_bound_2 ⊢
  letI iK : Algebra K0 (germ_abbrev ℂ) := intermediate_field_algebra_instance K0
  letI iK' : Algebra h_witness_5 (germ_abbrev ℂ) := intermediate_field_algebra_instance h_witness_5
  have height_bound_witness := @IsScalarTower.of_algebraMap_eq K0 h_witness_5 (germ_abbrev ℂ) _ _ _ _ (intermediate_field_algebra_instance h_witness_5) (intermediate_field_algebra_instance K0)
    (fun _ => rfl)
  let large_bound_formula : ℂ →ₐ[K0] germ_abbrev ℂ := { complex_germ_coe with commutes' := fun _ => rfl }
  have h_injective_25 : Function.Injective large_bound_formula := large_bound_formula.toRingHom.injective
  have hBs : AlgebraicIndependent K0 ((↑) : Set.range (large_bound_formula ∘ t) → germ_abbrev ℂ) :=
    (ht.map' h_injective_25).to_subtype_range
  have hBA : Set.range (large_bound_formula ∘ t) ⊆ Set.range (sequence_to_germ_tuple x') := by
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    show (Filter.Germ.ofFun (fun m => x' m i) : germ_abbrev ℂ) = (((fun _ => t i) : ℕ → ℂ) : germ_abbrev ℂ)
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [hI] with m hm
    exact hσ m hm i
  have log_height_bound_10 : Set.range (large_bound_formula ∘ t) ⊆ Set.range (algebraMap h_witness_5 (germ_abbrev ℂ)) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, h_in_subfield_gen i⟩, rfl⟩
  have h_nonzero_points_sum := @trans_gen_dim_inequality K0 h_witness_5 (germ_abbrev ℂ) _ _ _ _ (intermediate_field_algebra_instance h_witness_5) (intermediate_field_algebra_instance K0) height_bound_witness
    (Set.range (sequence_to_germ_tuple x')) _ hBs hBA log_height_bound_10
  have range_encard_eq : (Set.range (large_bound_formula ∘ t)).encard = I.encard := by
    rw [← Set.image_univ, (h_injective_25.comp tau_injective_at_zero).encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  rw [range_encard_eq] at h_nonzero_points_sum
  have hw : (w : ℕ∞) ≤ I.encard := by
    obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := (hI.and hC.1).exists
    have hb := scaled_transcendence_basis m
    rw [hm1] at hb
    rw [← matroid_basis_encard_eq_range_trans_degree hb]
    exact exponential_inverse_for_level_two.2
  calc ((n : ℕ) : ℕ∞) + w ≤ (r + ideal_geometry_conjectures.rank_in_subset h_witness_5 (Set.range (sequence_to_germ_tuple x'))) + I.encard :=
        add_le_add log_bound_2 hw
    _ = r + (ideal_geometry_conjectures.rank_in_subset h_witness_5 (Set.range (sequence_to_germ_tuple x')) + I.encard) := add_assoc _ _ _
    _ ≤ r + ideal_geometry_conjectures.rank_in_subset K0 (Set.range (sequence_to_germ_tuple x')) := add_le_add le_rfl h_nonzero_points_sum

open Filter Topology

def mvPolynomial_eval_eta (s : unit_interval) : matrix_entrywise_analytic_complex_structure_analytic_matrices →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : unit_interval => ℂ) s).comp matrix_entrywise_analytic_complex_structure_analytic_matrices.val

theorem eval_hom_apply (s : unit_interval) (f : matrix_entrywise_analytic_complex_structure_analytic_matrices) : mvPolynomial_eval_eta s f = (f : unit_interval → ℂ) s := rfl

theorem function_zero_iff_vanishes_everywhere (f : matrix_entrywise_analytic_complex_structure_analytic_matrices) : f = 0 ↔ ∀ s, (f : unit_interval → ℂ) s = 0 := by
  constructor
  · rintro rfl s
    rfl
  · intro h
    exact Subtype.ext (funext h)

theorem aeval_eval_commute_transcendence_degree_tools {σ : Type} (f : σ → matrix_entrywise_analytic_complex_structure_analytic_matrices) (H : MvPolynomial σ ℂ) (s : unit_interval) :
    (MvPolynomial.aeval f H : unit_interval → ℂ) s = MvPolynomial.eval (fun j => (f j : unit_interval → ℂ) s) H := by
  have h := MvPolynomial.comp_aeval_apply f (mvPolynomial_eval_eta s) H
  rw [eval_hom_apply] at h
  rw [h]
  rfl

theorem aeval_fraction_ring_compat [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] {σ : Type} (f : σ → matrix_entrywise_analytic_complex_structure_analytic_matrices) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (f j)) H =
      algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (MvPolynomial.aeval f H) :=
  (MvPolynomial.comp_aeval_apply f (IsScalarTower.toAlgHom ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)) H).symm

theorem aeval_fraction_ring_zero_iff [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] {σ : Type} (f : σ → matrix_entrywise_analytic_complex_structure_analytic_matrices) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (f j)) H = 0 ↔
      ∀ s : unit_interval, MvPolynomial.eval (fun j => (f j : unit_interval → ℂ) s) H = 0 := by
  rw [aeval_fraction_ring_compat, map_eq_zero_iff _ (IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)), function_zero_iff_vanishes_everywhere]
  simp only [aeval_eval_commute_transcendence_degree_tools]

theorem fin_two_eq_pair {β : Type} (u v : β) (f : Fin 2 → β) (rational_in_zmultiples_implies_zero : f 0 = u) (hf1 : f 1 = v) :
    f = ![u, v] := by
  funext j
  fin_cases j
  · exact rational_in_zmultiples_implies_zero
  · exact hf1

theorem mv_polynomial_aeval_eq_zero_iff_eval_eq_zero [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] (f1 f2 : matrix_entrywise_analytic_complex_structure_analytic_matrices) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval ![algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) f1, algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) f2] H = 0 ↔
      ∀ s : unit_interval, MvPolynomial.eval ![(f1 : unit_interval → ℂ) s, (f2 : unit_interval → ℂ) s] H = 0 := by
  have h := aeval_fraction_ring_zero_iff ![f1, f2] H
  have e1 : (fun j => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (![f1, f2] j)) =
      ![algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) f1, algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) f2] :=
    fin_two_eq_pair _ _ _ rfl rfl
  rw [e1] at h
  rw [h]
  refine forall_congr' fun s => ?_
  have e2 : (fun j => ((![f1, f2] j : matrix_entrywise_analytic_complex_structure_analytic_matrices) : unit_interval → ℂ) s) = ![(f1 : unit_interval → ℂ) s, (f2 : unit_interval → ℂ) s] :=
    fin_two_eq_pair _ _ _ rfl rfl
  rw [e2]

theorem analytic_function_in_subring (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioo 0 1)) :
    (fun s : unit_interval => f s) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices := by
  show ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : unit_interval, (fun s : unit_interval => f s) t = F t
  exact ⟨f, hf, fun _ => rfl⟩

theorem j_function_agrees_on_upper_half_plane {w : ℂ} (hw : 0 < w.im) : ideal_geometry_conjectures.upper_half_part w = abc_analytic_foundation.upper_half_part w := by
  unfold ideal_geometry_conjectures.upper_half_part abc_analytic_foundation.upper_half_part
  rw [dif_pos hw, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem j_function_equals_uplifted {w : ℂ} (hw : 0 < w.im) : ideal_geometry_conjectures.upper_half_part w = abc_analytic_foundation.j_invariant_abc_analytic_foundation ⟨w, hw⟩ := by
  unfold ideal_geometry_conjectures.upper_half_part
  rw [dif_pos hw]

theorem j_invariant_hecke_relation_self {w : ℂ} (hw : 0 < w.im) : j_related_by_hecke 1 (ideal_geometry_conjectures.upper_half_part w) (ideal_geometry_conjectures.upper_half_part w) := by
  rw [j_function_equals_uplifted hw]
  exact abc_analytic_foundation.hecke_one_reflexive_j _

theorem upper_half_part_analytic_at_positive_im (hJ1 : abc_analytic_foundation.P.galois_sum_bound) {w : ℂ} (hw : 0 < w.im) : AnalyticAt ℂ ideal_geometry_conjectures.upper_half_part w := by
  have hopen : IsOpen abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
    show IsOpen {u : ℂ | 0 < u.im}
    exact isOpen_lt continuous_const Complex.continuous_im
  have hmem : abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical ∈ 𝓝 w := hopen.mem_nhds hw
  have h1 : AnalyticAt ℂ abc_analytic_foundation.upper_half_part w := hJ1.1.1.analyticAt hmem
  refine h1.congr ?_
  filter_upwards [hmem] with u hu
  exact (j_function_agrees_on_upper_half_plane hu).symm

theorem j_function_analytic_at_composition (hJ1 : abc_analytic_foundation.P.galois_sum_bound) (f : ℝ → ℂ) (t : ℝ) (hf : AnalyticAt ℝ f t)
    (hw : 0 < (f t).im) : AnalyticAt ℝ (fun s => ideal_geometry_conjectures.upper_half_part (f s)) t :=
  ((upper_half_part_analytic_at_positive_im hJ1 hw).restrictScalars (𝕜 := ℝ)).comp hf

theorem j_function_continuous_on_composition (hJ1 : abc_analytic_foundation.P.galois_sum_bound) (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hasFDeriv_im_of_hasDerivAt : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (f t).im) :
    ContinuousOn (fun t => ideal_geometry_conjectures.upper_half_part (f t)) (Set.Icc 0 1) :=
  fun t ht => ((upper_half_part_analytic_at_positive_im hJ1 (hasFDeriv_im_of_hasDerivAt t ht)).continuousAt).comp_continuousWithinAt (hf t ht)

theorem continuous_agreement_on_closed_interval {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t :=
  Set.EqOn.of_subset_closure h hf hg Set.Ioo_subset_Icc_self
    (closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)).symm.subset

theorem polynomial_eval_eval_continuous (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => p.evalEval z.1 z.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => (Polynomial.monomial n a).evalEval z.1 z.2) =
        fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [Polynomial.evalEval, Polynomial.eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem hecke_relation_extends_to_closed_interval (h_class_poly_exists : abc_analytic_foundation.J.class_polynomial_exists) (N : ℕ) (f g : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, j_related_by_hecke N (f t) (g t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, j_related_by_hecke N (f t) (g t) := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (h (1 / 2) ⟨by norm_num, by norm_num⟩) (abc_analytic_foundation.no_hecke_zero _ _)
    · exact h0
  obtain ⟨Φ, -, hΦ⟩ := h_class_poly_exists N hN
  have hc : ContinuousOn (fun t => Φ.evalEval (f t) (g t)) (Set.Icc 0 1) :=
    (polynomial_eval_eval_continuous Φ).comp_continuousOn (hf.prodMk hg)
  have h2 := continuous_agreement_on_closed_interval hc continuousOn_const (fun t ht => (hΦ _ _).2 (h t ht))
  intro t ht
  exact (hΦ _ _).1 (h2 t ht)

theorem continuous_on_unit_interval_implies_constant {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ s s' : unit_interval, f s = f s') : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := by
  have s0 : unit_interval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 := continuous_agreement_on_closed_interval hf continuousOn_const (fun t ht => h ⟨t, ht⟩ s0)
  intro t ht
  rw [h2 t ht, h2 0 ⟨le_rfl, zero_le_one⟩]

theorem single_limit_set_seq_characterization {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (a : F) :
    a ∈ (AlgebraicIndependent.matroid C F).closure S ↔
      IsAlgebraic (IntermediateField.adjoin C S) a := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Iff.rfl

theorem adjoin_subset_matroid_closure_transcendence_degree_tools {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u : F)
    (hu : u ∈ IntermediateField.adjoin C S) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [single_limit_set_seq_characterization]
  exact isAlgebraic_algebraMap (⟨u, hu⟩ : IntermediateField.adjoin C S)

theorem quotient_in_matroid_closure {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u A B : F)
    (hA : A ∈ IntermediateField.adjoin C S) (hB : B ∈ IntermediateField.adjoin C S)
    (hAB : A ≠ 0 ∨ B ≠ 0) (h : A * u = B) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  have h_poly_coeff_nonneg : A ≠ 0 := by
    intro h0
    rcases hAB with h' | h'
    · exact h' h0
    · exact h' (by rw [← h, h0, zero_mul])
  have hu : u = B / A := (eq_div_iff h_poly_coeff_nonneg).2 (by rw [mul_comm]; exact h)
  apply adjoin_subset_matroid_closure_transcendence_degree_tools
  rw [hu]
  exact div_mem hB hA

theorem quadratic_root_in_matroid_closure {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u c2 c1 c0 : F)
    (h2 : c2 ∈ IntermediateField.adjoin C S) (h1 : c1 ∈ IntermediateField.adjoin C S)
    (h0 : c0 ∈ IntermediateField.adjoin C S) (norm_inv_two_complex_le_one : c2 ≠ 0)
    (h : c2 * u ^ 2 + c1 * u + c0 = 0) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [single_limit_set_seq_characterization]
  set E := IntermediateField.adjoin C S
  refine ⟨Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) * Polynomial.X +
    Polynomial.C (⟨c0, h0⟩ : E), ?_, ?_⟩
  · intro hp
    have h3 : (Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) *
        Polynomial.X + Polynomial.C (⟨c0, h0⟩ : E)).coeff 2 = (⟨c2, h2⟩ : E) := by
      simp
    rw [hp, Polynomial.coeff_zero] at h3
    exact norm_inv_two_complex_le_one (by simpa using congrArg Subtype.val h3.symm)
  · simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IntermediateField.algebraMap_apply]
    exact h

theorem no_nonzero_poly_vanishes_on_algebraically_independent_pair {C F : Type} [Field C] [Field F] [Algebra C F] {u v : F} (huv : u ≠ v)
    (hI : (AlgebraicIndependent.matroid C F).Indep {u, v}) (H : MvPolynomial (Fin 2) C)
    (hH : H ≠ 0) (h : MvPolynomial.aeval ![u, v] H = 0) : False := by
  have hi : AlgebraicIndependent C ((↑) : ({u, v} : Set F) → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp hI
  let f : Fin 2 → ({u, v} : Set F) := ![⟨u, by simp⟩, ⟨v, by simp⟩]
  have hf : Function.Injective f := by
    intro a b hab
    have boolean_component_weight := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd boolean_component_weight huv
    · exact absurd boolean_component_weight.symm huv
    · rfl
  have hcomp : ((↑) : ({u, v} : Set F) → F) ∘ f = ![u, v] := fin_two_eq_pair _ _ _ rfl rfl
  have h2 : MvPolynomial.aeval ((↑) : ({u, v} : Set F) → F) (MvPolynomial.rename f H) = 0 := by
    rw [MvPolynomial.aeval_rename, hcomp]
    exact h
  have h3 := (algebraicIndependent_iff.1 hi) _ h2
  exact hH (MvPolynomial.rename_injective f hf (by rw [h3, map_zero]))

theorem transcendence_degree_bound_from_pairwise_independence {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0) :
    ideal_geometry_conjectures.rank_in_subset C S ≤ 1 := by
  by_contra hlt
  have h2 : (2 : ℕ∞) ≤ ideal_geometry_conjectures.rank_in_subset C S := by
    have h1 : (1 : ℕ∞) < ideal_geometry_conjectures.rank_in_subset C S := lt_of_not_ge hlt
    have h3 := Order.add_one_le_of_lt h1
    rwa [one_add_one_eq_two] at h3
  obtain ⟨I, hIS, hI, hIc⟩ := Matroid.le_eRk_iff.1 h2
  obtain ⟨u, v, huv, rfl⟩ := Set.encard_eq_two.1 hIc
  obtain ⟨H, hH, h_alg_indep_apply⟩ := h u (hIS (by simp)) v (hIS (by simp)) huv
  exact no_nonzero_poly_vanishes_on_algebraically_independent_pair huv hI H hH h_alg_indep_apply

theorem transcendence_degree_one_implies_pairwise_relation {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : ideal_geometry_conjectures.rank_in_subset C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · subst huv
    refine ⟨MvPolynomial.X 0 - MvPolynomial.X 1, ?_, by simp⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → C)) h0
    simp at h1
  · by_contra kernel_nonzero
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro p hp
      by_contra hp0
      exact kernel_nonzero ⟨p, hp0, hp⟩
    have hr : Set.range ![u, v] = {u, v} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hI : (AlgebraicIndependent.matroid C F).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact hind.to_subtype_range' hr
    have h1 := hI.encard_le_eRk_of_subset subset_rfl
    rw [Set.encard_pair huv] at h1
    have h2 : (2 : ℕ∞) ≤ 1 := h1.trans h
    exact absurd h2 (by norm_num)

theorem scalar_multiple_preserves_polynomial_relation {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (H : MvPolynomial (Fin 2) C) (hH : H ≠ 0)
    (h : MvPolynomial.aeval ![algebraMap C F c * u, algebraMap C F c * v] H = 0) :
    ∃ H' : MvPolynomial (Fin 2) C, H' ≠ 0 ∧ MvPolynomial.aeval ![u, v] H' = 0 := by
  refine ⟨MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) H, ?_, ?_⟩
  · intro h0
    apply hH
    have h1 := congrArg (MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ * MvPolynomial.X j)) h0
    rw [MvPolynomial.bind₁_bind₁, map_zero] at h1
    have fiber_product_construction : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ *
        MvPolynomial.X j) (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
      funext j
      rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
        ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
    rw [fiber_product_construction, MvPolynomial.bind₁_X_left, AlgHom.id_apply] at h1
    exact h1
  · rw [MvPolynomial.aeval_bind₁]
    have hf : (fun j : Fin 2 => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X j)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      apply fin_two_eq_pair <;> simp
    rw [hf]
    exact h

theorem exists_lifting_for (zero_sets_countable_2 : zero_sets_countable) (kappa_injective : IntermediateField ℚ ℂ) [Countable kappa_injective] {n : ℕ}
    (integral_domain_embedding_with_height_bound : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) :
    ∃ s0 : unit_interval, ∀ p : MvPolynomial (Fin n) kappa_injective,
      MvPolynomial.aeval (fun i => (integral_domain_embedding_with_height_bound i : unit_interval → ℂ) s0) p = 0 →
        ∀ s : unit_interval, MvPolynomial.aeval (fun i => (integral_domain_embedding_with_height_bound i : unit_interval → ℂ) s) p = 0 := by
  let partial_sum_mul_element : MvPolynomial (Fin n) kappa_injective → matrix_entrywise_analytic_complex_structure_analytic_matrices := fun p =>
    MvPolynomial.aeval integral_domain_embedding_with_height_bound (MvPolynomial.map (algebraMap kappa_injective ℂ) p)
  have hfp : ∀ p s, (partial_sum_mul_element p : unit_interval → ℂ) s = MvPolynomial.aeval (fun i => (integral_domain_embedding_with_height_bound i : unit_interval → ℂ) s) p := by
    intro p s
    simp only [partial_sum_mul_element]
    rw [aeval_eval_commute_transcendence_degree_tools, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  haveI : Countable (MvPolynomial (Fin n) kappa_injective) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let diophantine_triple_conditions : Set unit_interval := ⋃ p ∈ {p : MvPolynomial (Fin n) kappa_injective | partial_sum_mul_element p ≠ 0},
    {s | (partial_sum_mul_element p : unit_interval → ℂ) s = 0}
  have volume_zero : diophantine_triple_conditions.Countable :=
    Set.Countable.biUnion (Set.to_countable _) (fun p hp =>
      zero_sets_countable_2 (partial_sum_mul_element p : unit_interval → ℂ) (partial_sum_mul_element p).2 (fun h => hp (Subtype.ext h)))
  have hunc : ¬ (Set.univ : Set unit_interval).Countable := by
    intro h
    have h1 := Cardinal.mk_Ioo_real (a := 0) (b := 1) (by norm_num)
    have h2 : Cardinal.mk unit_interval ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.2 (Set.countable_univ_iff.1 h)
    rw [h1] at h2
    exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain ⟨s0, hs0⟩ : ∃ s0 : unit_interval, s0 ∉ diophantine_triple_conditions := by
    by_contra hc
    push_neg at hc
    exact hunc (volume_zero.mono (fun s _ => hc s))
  refine ⟨s0, fun p hp s => ?_⟩
  by_contra kernel_nonzero
  have hp0 : partial_sum_mul_element p ≠ 0 := by
    intro h
    apply kernel_nonzero
    rw [← hfp, h]
    rfl
  exact hs0 (Set.mem_biUnion hp0 (by show (partial_sum_mul_element p : unit_interval → ℂ) s0 = 0; rw [hfp]; exact hp))

theorem aeval_commutes_with_map_to_complex [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] (kappa_injective : IntermediateField ℚ ℂ) {n : ℕ}
    (y : Fin n → FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (p : MvPolynomial (Fin n) kappa_injective) :
    MvPolynomial.aeval y p = MvPolynomial.aeval y (MvPolynomial.map (algebraMap kappa_injective ℂ) p) :=
  (MvPolynomial.aeval_map_algebraMap ℂ y p).symm

theorem countability_of_finitely_generated_adjoin_subset (K0 : IntermediateField ℚ ℂ) (hFG : K0.FG) {n : ℕ} (witt_index_inl : Fin n → ℂ)
    (J : Finset (Fin n)) : Countable (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) := by
  obtain ⟨S, hS⟩ := hFG
  have hK0 : (K0 : Set ℂ).Countable := by
    have h := adjoin_finset_countable (F := ℚ) (S : Set ℂ) S.countable_toSet
    rw [hS] at h
    exact Set.countable_coe_iff.1 h
  have hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
    (Algebraic.countable ℚ ℂ).mono (fun x hx => (mem_algebraicClosure_iff).1 hx)
  exact adjoin_finset_countable (F := ℚ) _ ((hQb.union hK0).union ((Set.toFinite _).image witt_index_inl).countable)

theorem algebraic_over_smaller_adjoin_implies_over_larger (kappa_injective : IntermediateField ℚ ℂ)
    (hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ kappa_injective) (x y : ℂ)
    (h : IsAlgebraic (IntermediateField.adjoin algebraic_closure_Q_in_C ({x} : Set ℂ)) y) :
    IsAlgebraic (IntermediateField.adjoin kappa_injective ({x} : Set ℂ)) y := by
  have hle : ∀ u ∈ IntermediateField.adjoin algebraic_closure_Q_in_C ({x} : Set ℂ),
      u ∈ IntermediateField.adjoin kappa_injective ({x} : Set ℂ) := by
    intro u hu
    have e1 := IntermediateField.restrictScalars_adjoin (F := ℚ)
      (algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) ({x} : Set ℂ)
    have e2 := IntermediateField.restrictScalars_adjoin (F := ℚ) kappa_injective ({x} : Set ℂ)
    have h1 : u ∈ IntermediateField.adjoin ℚ
        (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ {x}) := by
      rw [← e1]
      exact hu
    have h2 : u ∈ IntermediateField.adjoin ℚ ((kappa_injective : Set ℂ) ∪ {x}) := by
      refine IntermediateField.adjoin.mono _ _ _ ?_ h1
      intro v boolean_component_weight
      rcases boolean_component_weight with boolean_component_weight | boolean_component_weight
      · left
        exact hQb boolean_component_weight
      · right
        exact boolean_component_weight
    rw [← e2] at h2
    exact h2
  let φ : IntermediateField.adjoin algebraic_closure_Q_in_C ({x} : Set ℂ) →+* IntermediateField.adjoin kappa_injective ({x} : Set ℂ) :=
    { toFun := fun u => ⟨u, hle u u.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin algebraic_closure_Q_in_C ({x} : Set ℂ))
      (IntermediateField.adjoin kappa_injective ({x} : Set ℂ)) := φ.toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin algebraic_closure_Q_in_C ({x} : Set ℂ))
      (IntermediateField.adjoin kappa_injective ({x} : Set ℂ)) ℂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact h.tower_top (IntermediateField.adjoin kappa_injective ({x} : Set ℂ))

theorem derivation_product_rule_on_fraction_ring [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] (D : Derivation ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices))
    (hD : ∀ f : matrix_entrywise_analytic_complex_structure_analytic_matrices, ∃ g : matrix_entrywise_analytic_complex_structure_analytic_matrices, (g : unit_interval → ℂ) = dot_product_eval f ∧
      D (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) f) = algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) g)
    (f u w : matrix_entrywise_analytic_complex_structure_analytic_matrices) (h : ∀ s, dot_product_eval f s = dot_product_eval u s * (w : unit_interval → ℂ) s) :
    D (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) f) =
      D (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) u) * algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) w := by
  obtain ⟨product_at_index_definition, hgf, hDf⟩ := hD f
  obtain ⟨unit_determinant_in_group, hgu, h_dual_deriv_2⟩ := hD u
  have hg : product_at_index_definition = unit_determinant_in_group * w := by
    apply Subtype.ext
    funext s
    show (product_at_index_definition : unit_interval → ℂ) s = (unit_determinant_in_group : unit_interval → ℂ) s * (w : unit_interval → ℂ) s
    rw [hgf, hgu]
    exact h s
  rw [hDf, h_dual_deriv_2, hg, map_mul]

theorem j_invariant_formula_lifts_to_fraction_ring [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] (Q R X : matrix_entrywise_analytic_complex_structure_analytic_matrices) (hQR : ∀ s, (Q : unit_interval → ℂ) s ^ 3 ≠ (R : unit_interval → ℂ) s ^ 2)
    (hX : ∀ s, 1728 * (Q : unit_interval → ℂ) s ^ 3 / ((Q : unit_interval → ℂ) s ^ 3 - (R : unit_interval → ℂ) s ^ 2) =
      (X : unit_interval → ℂ) s) (s0 : unit_interval) :
    1728 * algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) Q ^ 3 /
        (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) Q ^ 3 - algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) R ^ 2) =
      algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) X := by
  have injective_height := IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)
  have hden : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) Q ^ 3 - algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) R ^ 2 ≠ 0 := by
    rw [← map_pow, ← map_pow, ← map_sub]
    intro h0
    have h1 : Q ^ 3 - R ^ 2 = 0 := injective_height (by rw [h0, map_zero])
    have h2 := congrArg (fun f : matrix_entrywise_analytic_complex_structure_analytic_matrices => (f : unit_interval → ℂ) s0) h1
    simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.sub_apply, Pi.pow_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply] at h2
    exact hQR s0 (sub_eq_zero.1 h2)
  rw [div_eq_iff hden]
  have h3 : (1728 : matrix_entrywise_analytic_complex_structure_analytic_matrices) * Q ^ 3 = X * (Q ^ 3 - R ^ 2) := by
    apply Subtype.ext
    funext s
    have hs := hX s
    have hd : (Q : unit_interval → ℂ) s ^ 3 - (R : unit_interval → ℂ) s ^ 2 ≠ 0 := sub_ne_zero.2 (hQR s)
    rw [div_eq_iff hd] at hs
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.mul_apply,
      Pi.sub_apply, Pi.pow_apply]
    rw [← hs]
    rfl
  have h4 := congrArg (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)) h3
  simp only [map_mul, map_sub, map_pow, map_ofNat] at h4
  exact h4

theorem finite_coprime_reps_dedekind {n : ℕ} (U : Finset (Fin n)) (respects_quadratic_scaling : Fin n → Fin n → Prop)
    (hsymm : ∀ i k, respects_quadratic_scaling i k → respects_quadratic_scaling k i) (hrefl : ∀ i, respects_quadratic_scaling i i) :
    ∃ T1 : Finset (Fin n), T1 ⊆ U ∧ (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ¬ respects_quadratic_scaling i k) ∧
      ∀ i ∈ U, ∃ k ∈ T1, respects_quadratic_scaling i k := by
  classical
  let P : Finset (Finset (Fin n)) :=
    U.powerset.filter (fun A => ∀ i ∈ A, ∀ k ∈ A, i ≠ k → ¬ respects_quadratic_scaling i k)
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨T1, hmax_card, hmax⟩ := Finset.exists_max_image P Finset.card hP
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at hmax_card
  refine ⟨T1, hmax_card.1, hmax_card.2, fun i hi => ?_⟩
  by_cases h_mem_subring : i ∈ T1
  · exact ⟨i, h_mem_subring, hrefl i⟩
  by_contra hno
  push_neg at hno
  have h_algebraic_indep_2 : insert i T1 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hi hmax_card.1, fun x hx y hy hxy => ?_⟩
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hno y hy
    · exact fun h => hno x hx (hsymm _ _ h)
    · exact hmax_card.2 x hx y hy hxy
  have h1 := hmax _ h_algebraic_indep_2
  rw [Finset.card_insert_of_notMem h_mem_subring] at h1
  omega


section gen
variable [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] [FaithfulSMul ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)]

theorem mobius_solution_in_matroid_closure_linear (S : Set (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)) (p q r s w v : matrix_entrywise_analytic_complex_structure_analytic_matrices) (s0 : unit_interval)
    (hp : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) s ∈ IntermediateField.adjoin ℂ S)
    (hw : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) w ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = v * (r * w + s))
    (differentiability_of_matrix_determinant : (p : unit_interval → ℂ) s0 * (s : unit_interval → ℂ) s0 - (q : unit_interval → ℂ) s0 * (r : unit_interval → ℂ) s0 ≠ 0) :
    algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)).closure S := by
  have injective_height := IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)
  have hA : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (r * w + s) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hr hw) hs
  have hB : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (p * w + q) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hp hw) hq
  refine quotient_in_matroid_closure S _ _ _ hA hB ?_ ?_
  · by_contra hc
    push_neg at hc
    obtain ⟨h_poly_coeff_nonneg, hB0⟩ := hc
    have hA1 : (r : unit_interval → ℂ) s0 * (w : unit_interval → ℂ) s0 + (s : unit_interval → ℂ) s0 = 0 :=
      congrArg (fun f : matrix_entrywise_analytic_complex_structure_analytic_matrices => (f : unit_interval → ℂ) s0) (injective_height (h_poly_coeff_nonneg.trans (map_zero _).symm))
    have hB1 : (p : unit_interval → ℂ) s0 * (w : unit_interval → ℂ) s0 + (q : unit_interval → ℂ) s0 = 0 :=
      congrArg (fun f : matrix_entrywise_analytic_complex_structure_analytic_matrices => (f : unit_interval → ℂ) s0) (injective_height (hB0.trans (map_zero _).symm))
    apply differentiability_of_matrix_determinant
    linear_combination ((p : unit_interval → ℂ) s0) * hA1 - ((r : unit_interval → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)) (by rw [hm]; exact mul_comm _ _)

theorem quadratic_fixed_point_in_matroid_closure (S : Set (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)) (p q r s v : matrix_entrywise_analytic_complex_structure_analytic_matrices) (s0 : unit_interval)
    (hp : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * v + q = v * (r * v + s)) (hr0 : (r : unit_interval → ℂ) s0 ≠ 0) :
    algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)).closure S := by
  have injective_height := IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)
  refine quadratic_root_in_matroid_closure S _ (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) r)
    (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) s - algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) p)
    (- algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) q) hr (sub_mem hs hp) (neg_mem hq) ?_ ?_
  · intro h0
    exact hr0 (congrArg (fun f : matrix_entrywise_analytic_complex_structure_analytic_matrices => (f : unit_interval → ℂ) s0) (injective_height (h0.trans (map_zero _).symm)))
  · have h2 := congrArg (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)) hm
    simp only [map_add, map_mul] at h2
    linear_combination (-1 : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) * h2

theorem scaled_mobius_solution_in_matroid_closure (S : Set (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)) (p q r s w : matrix_entrywise_analytic_complex_structure_analytic_matrices) (c : ℂ) (s0 : unit_interval)
    (hp : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices c * (r * w + s))
    (differentiability_of_matrix_determinant : (p : unit_interval → ℂ) s0 * (s : unit_interval → ℂ) s0 - (q : unit_interval → ℂ) s0 * (r : unit_interval → ℂ) s0 ≠ 0) :
    algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) w ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)).closure S := by
  have injective_height := IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)
  have hc : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices c) ∈ IntermediateField.adjoin ℂ S := by
    rw [← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ _
  have hA : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (p - algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices c * r) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem hp (mul_mem hc hr)
  have hB : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices c * s - q) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem hc hs) hq
  refine quotient_in_matroid_closure S _ _ _ hA hB ?_ ?_
  · by_contra hcon
    push_neg at hcon
    obtain ⟨h_poly_coeff_nonneg, hB0⟩ := hcon
    have hA1 : (p : unit_interval → ℂ) s0 - c * (r : unit_interval → ℂ) s0 = 0 :=
      congrArg (fun f : matrix_entrywise_analytic_complex_structure_analytic_matrices => (f : unit_interval → ℂ) s0) (injective_height (h_poly_coeff_nonneg.trans (map_zero _).symm))
    have hB1 : c * (s : unit_interval → ℂ) s0 - (q : unit_interval → ℂ) s0 = 0 :=
      congrArg (fun f : matrix_entrywise_analytic_complex_structure_analytic_matrices => (f : unit_interval → ℂ) s0) (injective_height (hB0.trans (map_zero _).symm))
    apply differentiability_of_matrix_determinant
    linear_combination ((s : unit_interval → ℂ) s0) * hA1 + ((r : unit_interval → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)) (by linear_combination hm)

end gen

theorem transcendence_degree_bound_from_path_data [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] [FaithfulSMul ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)] {n : ℕ} (T main_structure_valuation_subgroup_factorization : Finset (Fin n)) (a : Fin n → Fin n)
    (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (z : ℝ → Fin n → ℂ) (witt_index_inl : Fin n → ℂ) (h_intro_126 : CoefficientData T main_structure_valuation_subgroup_factorization a witt_index_inl) (h_min_bound_2 : is_gamma_transform_of quadratic_form_bound_span a main_structure_valuation_subgroup_factorization g z)
    (J : Finset (Fin n)) (left_kernel_of_one_minus_eps : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
    (Z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i s, (Z i : unit_interval → ℂ) s = z s i) :
    ∃ S : Set (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices),
      ideal_geometry_conjectures.rank_in_subset ℂ S ≤ 1 + ((T.card - ((J \ main_structure_valuation_subgroup_factorization).image a).card : ℕ) : ℕ∞) ∧
      ∀ i, algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (Z i) ∈
        (AlgebraicIndependent.matroid ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)).closure S := by
  classical
  obtain ⟨hgA, -, -, existence_special_eigenvector, hH⟩ := h_min_bound_2
  obtain ⟨-, h_second_component_16, -, hoff⟩ := h_intro_126
  have hIoo : ∀ s : unit_interval, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : unit_interval := ⟨1 / 2, by norm_num, by norm_num⟩
  have injective_height := IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)
  let isomorphism_data_affine_map_intertwining : Fin n → Fin 2 → Fin 2 → matrix_entrywise_analytic_complex_structure_analytic_matrices := fun i r s =>
    ⟨fun u => g u i r s, analytic_function_in_subring _ (hgA i r s).2⟩
  let fraction_ring_set : Set (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) :=
    Set.range (fun q : Fin n × Fin 2 × Fin 2 => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (isomorphism_data_affine_map_intertwining q.1 q.2.1 q.2.2))
  let X := (J \ main_structure_valuation_subgroup_factorization).image a
  let definable_by_bounded_degree_polynomials : Set (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) := (fun k => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (Z k)) '' ↑(T \ X)
  have h_norm_le_t : X ⊆ T := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact (hoff j (Finset.mem_sdiff.1 hj).2).1
  have h_prime_data : ∀ S : Set (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices), fraction_ring_set ⊆ S → ∀ i r s,
      algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (isomorphism_data_affine_map_intertwining i r s) ∈ IntermediateField.adjoin ℂ S :=
    fun S hS i r s => IntermediateField.subset_adjoin ℂ S (hS ⟨(i, r, s), rfl⟩)
  have symplectic_eta_identity : ∀ i, isomorphism_data_affine_map_intertwining i 0 0 * Z (a i) + isomorphism_data_affine_map_intertwining i 0 1 = Z i * (isomorphism_data_affine_map_intertwining i 1 0 * Z (a i) + isomorphism_data_affine_map_intertwining i 1 1) := by
    intro i
    apply Subtype.ext
    funext s
    show g s i 0 0 * (Z (a i) : unit_interval → ℂ) s + g s i 0 1 =
      (Z i : unit_interval → ℂ) s * (g s i 1 0 * (Z (a i) : unit_interval → ℂ) s + g s i 1 1)
    rw [one_point_weighted_sum_probabilistic_independence_bounds, one_point_weighted_sum_probabilistic_independence_bounds]
    exact ((existence_special_eigenvector s (hIoo s)).2 i).2.2.1
  have differentiability_of_matrix_determinant : ∀ i (s : unit_interval), g s i 0 0 * g s i 1 1 - g s i 0 1 * g s i 1 0 ≠ 0 := by
    intro i s
    rw [← Matrix.det_fin_two]
    exact ((existence_special_eigenvector s (hIoo s)).2 i).2.1
  have hdet' : ∀ i, (isomorphism_data_affine_map_intertwining i 0 0 : unit_interval → ℂ) s0 * (isomorphism_data_affine_map_intertwining i 1 1 : unit_interval → ℂ) s0 -
      (isomorphism_data_affine_map_intertwining i 0 1 : unit_interval → ℂ) s0 * (isomorphism_data_affine_map_intertwining i 1 0 : unit_interval → ℂ) s0 ≠ 0 := fun i => differentiability_of_matrix_determinant i s0
  have h_linear_map : ∀ i, ∀ S : Set (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices), fraction_ring_set ⊆ S →
      algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (Z (a i)) ∈ S →
        algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (Z i) ∈ M.closure S := fun i S h_log_height_6 hZS =>
    mobius_solution_in_matroid_closure_linear S _ _ _ _ _ _ s0 (h_prime_data S h_log_height_6 _ _ _) (h_prime_data S h_log_height_6 _ _ _) (h_prime_data S h_log_height_6 _ _ _)
      (h_prime_data S h_log_height_6 _ _ _) (IntermediateField.subset_adjoin ℂ S hZS) (symplectic_eta_identity i) (hdet' i)
  have preservation : ∀ i ∈ main_structure_valuation_subgroup_factorization, ∀ S : Set (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices), fraction_ring_set ⊆ S →
      algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (Z i) ∈ M.closure S := by
    intro i hi S h_log_height_6
    have hm := symplectic_eta_identity i
    rw [h_second_component_16 i hi] at hm
    exact quadratic_fixed_point_in_matroid_closure S _ _ _ _ _ s0 (h_prime_data S h_log_height_6 _ _ _) (h_prime_data S h_log_height_6 _ _ _) (h_prime_data S h_log_height_6 _ _ _)
      (h_prime_data S h_log_height_6 _ _ _) hm (((existence_special_eigenvector s0 (hIoo s0)).2 i).2.2.2 hi)
  have hjc : ∀ j ∈ J, j ∉ main_structure_valuation_subgroup_factorization → ∀ S : Set (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices), fraction_ring_set ⊆ S →
      algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (Z (a j)) ∈ M.closure S := by
    intro j hj _ S h_log_height_6
    have hconst : Z j = algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (z 0 j) := by
      apply Subtype.ext
      funext s
      show (Z j : unit_interval → ℂ) s = z 0 j
      rw [one_point_weighted_sum_probabilistic_independence_bounds]
      exact (left_kernel_of_one_minus_eps j).1 hj s (hIoo s)
    have hm := symplectic_eta_identity j
    rw [hconst] at hm
    exact scaled_mobius_solution_in_matroid_closure S _ _ _ _ _ _ s0 (h_prime_data S h_log_height_6 _ _ _) (h_prime_data S h_log_height_6 _ _ _) (h_prime_data S h_log_height_6 _ _ _)
      (h_prime_data S h_log_height_6 _ _ _) hm (hdet' j)
  have h_in_closure : ∀ i, algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (Z i) ∈ M.closure (fraction_ring_set ∪ definable_by_bounded_degree_polynomials) := by
    intro i
    by_cases hi : i ∈ main_structure_valuation_subgroup_factorization
    · exact preservation i hi _ Set.subset_union_left
    · obtain ⟨h_23, -, -⟩ := hoff i hi
      have h_nonneg_product_26 : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (Z (a i)) ∈ M.closure (fraction_ring_set ∪ definable_by_bounded_degree_polynomials) := by
        by_cases hX : a i ∈ X
        · obtain ⟨j, hj, h_val_lt_one_2⟩ := Finset.mem_image.1 hX
          rw [Finset.mem_sdiff] at hj
          rw [← h_val_lt_one_2]
          exact hjc j hj.1 hj.2 _ Set.subset_union_left
        · exact M.subset_closure _ (Set.subset_univ _)
            (Or.inr ⟨a i, Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨h_23, hX⟩), rfl⟩)
      have h1 := h_linear_map i (fraction_ring_set ∪ {algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (Z (a i))})
        Set.subset_union_left (Or.inr rfl)
      exact M.closure_subset_closure_of_subset_closure
        (Set.union_subset (Set.subset_union_left.trans (M.subset_closure _ (Set.subset_univ _)))
          (Set.singleton_subset_iff.2 h_nonneg_product_26)) h1
  have wronskian_valuation_bounds : ideal_geometry_conjectures.rank_in_subset ℂ fraction_ring_set ≤ 1 := by
    apply transcendence_degree_bound_from_pairwise_independence
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _
    obtain ⟨H, h_alg_indep_apply, h_nonneg_16⟩ := hH p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2
    exact ⟨H, h_alg_indep_apply, (mv_polynomial_aeval_eq_zero_iff_eval_eq_zero _ _ H).2 (fun s => h_nonneg_16 s (hIoo s))⟩
  have h_coeff_bounded_3 : ideal_geometry_conjectures.rank_in_subset ℂ definable_by_bounded_degree_polynomials ≤ ((T.card - X.card : ℕ) : ℕ∞) := by
    refine (M.eRk_le_encard definable_by_bounded_degree_polynomials).trans ((Set.encard_image_le _ _).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_sdiff_of_subset h_norm_le_t]
  refine ⟨fraction_ring_set ∪ definable_by_bounded_degree_polynomials, ?_, h_in_closure⟩
  calc ideal_geometry_conjectures.rank_in_subset ℂ (fraction_ring_set ∪ definable_by_bounded_degree_polynomials) ≤ ideal_geometry_conjectures.rank_in_subset ℂ fraction_ring_set + ideal_geometry_conjectures.rank_in_subset ℂ definable_by_bounded_degree_polynomials := M.eRk_union_le_eRk_add_eRk _ _
    _ ≤ 1 + ((T.card - X.card : ℕ) : ℕ∞) := add_le_add wronskian_valuation_bounds h_coeff_bounded_3

theorem cardinality_bound_from_independent_subset [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] [FaithfulSMul ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)] (h_deriv_bound_5 : ideal_geometry_conjectures.derivation_algebraic_independence_bound) (h_derivation_closure : derivation_closure_property_germ_foundation)
    (r_ge_four : asymptotic_height_bound) (analytic_approx_3 : analytic_diophantine_approximation) (h_class_poly_exists : abc_analytic_foundation.J.class_polynomial_exists) (hJ1 : abc_analytic_foundation.P.galois_sum_bound) {n : ℕ} (T main_structure_valuation_subgroup_factorization : Finset (Fin n))
    (a : Fin n → Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (witt_index_inl : Fin n → ℂ)
    (h_intro_126 : CoefficientData T main_structure_valuation_subgroup_factorization a witt_index_inl) (h_min_bound_2 : is_gamma_transform_of quadratic_form_bound_span a main_structure_valuation_subgroup_factorization g z) (J : Finset (Fin n))
    (left_kernel_of_one_minus_eps : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) (T1 : Finset (Fin n))
    (term_efzqdl : Disjoint T1 J) (h_nonempty_2 : T1.Nonempty)
    (h_submodule_pow_le : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part (z t i)) (ideal_geometry_conjectures.upper_half_part (z t k)))
    (Z integral_domain_embedding_with_height_bound : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i s, (Z i : unit_interval → ℂ) s = z s i)
    (h_commutator_shift : ∀ i s, (integral_domain_embedding_with_height_bound i : unit_interval → ℂ) s = ideal_geometry_conjectures.upper_half_part (z s i)) :
    (T1.card : ℕ∞) ≤ ((T.card - ((J \ main_structure_valuation_subgroup_factorization).image a).card : ℕ) : ℕ∞) +
      ideal_geometry_conjectures.rank_in_subset ℂ ((fun i => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_domain_embedding_with_height_bound i)) '' ↑T1) := by
  classical
  have h_copied := h_min_bound_2
  obtain ⟨-, h_z_in_analytic, -, existence_special_eigenvector, -⟩ := h_min_bound_2
  have hasFDeriv_im_of_hasDerivAt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((existence_special_eigenvector t ht).2 i).1
  have hIoo : ∀ s : unit_interval, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : unit_interval := ⟨1 / 2, by norm_num, by norm_num⟩
  have injective_height := IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)
  have hz : ∀ i (s : unit_interval), 0 < ((Z i : unit_interval → ℂ) s).im := fun i s => by
    rw [one_point_weighted_sum_probabilistic_independence_bounds]
    exact hasFDeriv_im_of_hasDerivAt s (hIoo s) i
  have z_injective : ∀ i, i ∉ J → ∃ s s' : unit_interval, (Z i : unit_interval → ℂ) s ≠ (Z i : unit_interval → ℂ) s' := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [left_kernel_of_one_minus_eps]
    exact continuous_on_unit_interval_implies_constant (h_z_in_analytic i).1 (fun s s' => by
      show z s i = z s' i
      rw [← one_point_weighted_sum_probabilistic_independence_bounds, ← one_point_weighted_sum_probabilistic_independence_bounds]
      exact hc s s')
  have term_ljblap := fun i => r_ge_four (Z i : unit_interval → ℂ) (Z i).2 (hz i)
  let commuting_subalgebra_def : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices := fun i => ⟨_, (term_ljblap i).1⟩
  let proportional_to_algebraic : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices := fun i => ⟨_, (term_ljblap i).2.1⟩
  let integral_fixed_point_structure : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices := fun i => ⟨_, (term_ljblap i).2.2.1⟩
  let uniformly_expressible_family : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices := fun i => ⟨_, (term_ljblap i).2.2.2.1⟩
  have heqs : ∀ i (s : unit_interval),
      dot_product_eval (proportional_to_algebraic i) s = dot_product_eval (commuting_subalgebra_def i) s * ((proportional_to_algebraic i : unit_interval → ℂ) s ^ 2 - (integral_fixed_point_structure i : unit_interval → ℂ) s) ∧
      dot_product_eval (integral_fixed_point_structure i) s = dot_product_eval (commuting_subalgebra_def i) s * (4 * ((proportional_to_algebraic i : unit_interval → ℂ) s * (integral_fixed_point_structure i : unit_interval → ℂ) s -
        (uniformly_expressible_family i : unit_interval → ℂ) s)) ∧
      dot_product_eval (uniformly_expressible_family i) s = dot_product_eval (commuting_subalgebra_def i) s * (6 * ((proportional_to_algebraic i : unit_interval → ℂ) s * (uniformly_expressible_family i : unit_interval → ℂ) s -
        (integral_fixed_point_structure i : unit_interval → ℂ) s ^ 2)) ∧
      (integral_fixed_point_structure i : unit_interval → ℂ) s ^ 3 ≠ (uniformly_expressible_family i : unit_interval → ℂ) s ^ 2 ∧
      1728 * (integral_fixed_point_structure i : unit_interval → ℂ) s ^ 3 / ((integral_fixed_point_structure i : unit_interval → ℂ) s ^ 3 - (uniformly_expressible_family i : unit_interval → ℂ) s ^ 2) =
        (integral_domain_embedding_with_height_bound i : unit_interval → ℂ) s := by
    intro i s
    have h := (term_ljblap i).2.2.2.2.1 s
    dsimp only at h
    obtain ⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication⟩ := h
    refine ⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, ?_⟩
    rw [h_commutator_shift, ← one_point_weighted_sum_probabilistic_independence_bounds]
    exact bounded_height_and_index_main_implication
  set c0 : ℂ := 2 * ↑Real.pi * Complex.I / 12 with hc0_2
  have hc0 : c0 ≠ 0 := by
    rw [hc0_2]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) (by norm_num)
  have htA : ∀ j, commuting_subalgebra_def j = algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices c0 * Z j := by
    intro j
    apply Subtype.ext
    funext s
    show 2 * ↑Real.pi * Complex.I * (Z j : unit_interval → ℂ) s / 12 = c0 * (Z j : unit_interval → ℂ) s
    rw [hc0_2]
    ring
  have h_norm_sq_nonneg : ∀ j, algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (commuting_subalgebra_def j) =
      algebraMap ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) c0 * algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (Z j) := by
    intro j
    rw [htA, map_mul, ← IsScalarTower.algebraMap_apply]
  unfold derivation_closure_property_germ_foundation at h_derivation_closure
  obtain ⟨D, hD1, local_cont_diff_congruence⟩ := @h_derivation_closure inferInstance
  haveI : Nonempty T1 := ⟨⟨h_nonempty_2.choose, h_nonempty_2.choose_spec⟩⟩
  have h_diff_det : ∀ i : T1, D (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (commuting_subalgebra_def i)) ≠ 0 := by
    intro i h0
    obtain ⟨c, hc⟩ := local_cont_diff_congruence _ h0
    rw [IsScalarTower.algebraMap_apply ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)] at hc
    have norm_inv_two_complex_le_one := injective_height hc
    obtain ⟨s, s', hss⟩ := z_injective i (Finset.disjoint_left.1 term_efzqdl i.2)
    have e1 : c = 2 * ↑Real.pi * Complex.I * (Z i : unit_interval → ℂ) s / 12 :=
      congrArg (fun f : matrix_entrywise_analytic_complex_structure_analytic_matrices => (f : unit_interval → ℂ) s) norm_inv_two_complex_le_one
    have e2 : c = 2 * ↑Real.pi * Complex.I * (Z i : unit_interval → ℂ) s' / 12 :=
      congrArg (fun f : matrix_entrywise_analytic_complex_structure_analytic_matrices => (f : unit_interval → ℂ) s') norm_inv_two_complex_le_one
    apply hss
    have h3 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at h3
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) h3
  have hQR : ∀ i : T1, algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_fixed_point_structure i) ^ 3 ≠
      algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (uniformly_expressible_family i) ^ 2 := by
    intro i h0
    rw [← map_pow, ← map_pow] at h0
    have h1 := injective_height h0
    have h2 : (integral_fixed_point_structure i : unit_interval → ℂ) s0 ^ 3 = (uniformly_expressible_family i : unit_interval → ℂ) s0 ^ 2 :=
      congrArg (fun f : matrix_entrywise_analytic_complex_structure_analytic_matrices => (f : unit_interval → ℂ) s0) h1
    exact (heqs i s0).2.2.2.1 h2
  have q_exists : ∀ i : T1,
      D (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (proportional_to_algebraic i)) = D (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (commuting_subalgebra_def i)) *
        (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (proportional_to_algebraic i) ^ 2 - algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_fixed_point_structure i)) ∧
      D (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_fixed_point_structure i)) = D (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (commuting_subalgebra_def i)) *
        (4 * (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (proportional_to_algebraic i) * algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_fixed_point_structure i) -
          algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (uniformly_expressible_family i))) ∧
      D (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (uniformly_expressible_family i)) = D (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (commuting_subalgebra_def i)) *
        (6 * (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (proportional_to_algebraic i) * algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (uniformly_expressible_family i) -
          algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_fixed_point_structure i) ^ 2)) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [derivation_product_rule_on_fraction_ring D hD1 (proportional_to_algebraic i) (commuting_subalgebra_def i) (proportional_to_algebraic i ^ 2 - integral_fixed_point_structure i) (fun s => (heqs i s).1), map_sub, map_pow]
    · rw [derivation_product_rule_on_fraction_ring D hD1 (integral_fixed_point_structure i) (commuting_subalgebra_def i) (algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices 4 * (proportional_to_algebraic i * integral_fixed_point_structure i - uniformly_expressible_family i))
        (fun s => (heqs i s).2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul]
    · rw [derivation_product_rule_on_fraction_ring D hD1 (uniformly_expressible_family i) (commuting_subalgebra_def i) (algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices 6 * (proportional_to_algebraic i * uniformly_expressible_family i - integral_fixed_point_structure i ^ 2))
        (fun s => (heqs i s).2.2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul, map_pow]
  have hxx : ∀ i : T1, ideal_geometry_conjectures.append_five (fun j : T1 => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_fixed_point_structure j))
      (fun j : T1 => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (uniformly_expressible_family j)) i =
        algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_domain_embedding_with_height_bound i) := fun i =>
    j_invariant_formula_lifts_to_fraction_ring (integral_fixed_point_structure i) (uniformly_expressible_family i) (integral_domain_embedding_with_height_bound i) (fun s => (heqs i s).2.2.2.1) (fun s => (heqs i s).2.2.2.2) s0
  rcases h_deriv_bound_5 ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) D local_cont_diff_congruence T1 (fun i => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (commuting_subalgebra_def i))
      (fun i => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (proportional_to_algebraic i)) (fun i => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_fixed_point_structure i))
      (fun i => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (uniformly_expressible_family i)) h_diff_det hQR q_exists with hA | ⟨i, k, hik, hr1, norm_inv_two_real_le_one⟩
  · have hrx : Set.range (ideal_geometry_conjectures.append_five (fun j : T1 => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_fixed_point_structure j))
        (fun j : T1 => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (uniformly_expressible_family j))) =
          (fun i => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_domain_embedding_with_height_bound i)) '' ↑T1 := by
      ext u
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.2, (hxx i).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, hxx ⟨i, hi⟩⟩
    obtain ⟨S, hS, hZS⟩ := transcendence_degree_bound_from_path_data T main_structure_valuation_subgroup_factorization a quadratic_form_bound_span g z witt_index_inl h_intro_126 h_copied J left_kernel_of_one_minus_eps Z one_point_weighted_sum_probabilistic_independence_bounds
    have htS : Set.range (fun i : T1 => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (commuting_subalgebra_def i)) ⊆ M.closure S := by
      rintro _ ⟨i, rfl⟩
      have h1 : algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (commuting_subalgebra_def i) ∈
          M.closure {algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (Z i)} := by
        apply adjoin_subset_matroid_closure_transcendence_degree_tools
        rw [h_norm_sq_nonneg]
        exact mul_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin _ _ rfl)
      exact M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.2 (hZS i)) h1
    have monic_root_height_bound : ideal_geometry_conjectures.rank_in_subset ℂ (Set.range fun i : T1 => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (commuting_subalgebra_def i)) ≤
        1 + ((T.card - ((J \ main_structure_valuation_subgroup_factorization).image a).card : ℕ) : ℕ∞) :=
      ((M.eRk_mono htS).trans (M.eRk_closure_eq S).le).trans hS
    rw [hrx, Fintype.card_coe] at hA
    have h := hA.trans (add_le_add monic_root_height_bound le_rfl)
    generalize ideal_geometry_conjectures.rank_in_subset ℂ ((fun i => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_domain_embedding_with_height_bound i)) '' ↑T1) = r at h ⊢
    induction r using ENat.recTopCoe with
    | top => simp
    | coe r =>
      norm_cast at h ⊢
      omega
  · exfalso
    have hik' : (i : Fin n) ≠ k := fun h => hik (Subtype.ext h)
    beta_reduce at hr1 norm_inv_two_real_le_one
    obtain ⟨H, h_alg_indep_apply, h_nonneg_16⟩ := transcendence_degree_one_implies_pairwise_relation _ _ hr1
    rw [h_norm_sq_nonneg, h_norm_sq_nonneg] at h_nonneg_16
    obtain ⟨H', height_pos_x, scalar_relation⟩ := scalar_multiple_preserves_polynomial_relation c0 hc0 _ _ H h_alg_indep_apply h_nonneg_16
    rw [mv_polynomial_aeval_eq_zero_iff_eval_eq_zero] at scalar_relation
    obtain ⟨G, h_min_spec, const_fn_bound⟩ := transcendence_degree_one_implies_pairwise_relation _ _ norm_inv_two_real_le_one
    rw [hxx, hxx, mv_polynomial_aeval_eq_zero_iff_eval_eq_zero] at const_fn_bound
    obtain ⟨N, -, hN⟩ := analytic_approx_3 (Z i) (Z k) (Z i).2 (Z k).2 (hz i) (hz k)
      (z_injective i (Finset.disjoint_left.1 term_efzqdl i.2)) (z_injective k (Finset.disjoint_left.1 term_efzqdl k.2))
      H' G height_pos_x h_min_spec scalar_relation (fun s => by rw [one_point_weighted_sum_probabilistic_independence_bounds, one_point_weighted_sum_probabilistic_independence_bounds, ← h_commutator_shift, ← h_commutator_shift]; exact const_fn_bound s)
    refine h_submodule_pow_le i i.2 k k.2 hik' N (hecke_relation_extends_to_closed_interval h_class_poly_exists N _ _
      (j_function_continuous_on_composition hJ1 _ (h_z_in_analytic i).1 (fun t ht => hasFDeriv_im_of_hasDerivAt t ht i))
      (j_function_continuous_on_composition hJ1 _ (h_z_in_analytic k).1 (fun t ht => hasFDeriv_im_of_hasDerivAt t ht k)) (fun t ht => ?_))
    have h5 := hN ⟨t, ht⟩
    rw [one_point_weighted_sum_probabilistic_independence_bounds, one_point_weighted_sum_probabilistic_independence_bounds] at h5
    exact h5

theorem image_bound_implies_coefficient_bound (h_tower_le : ideal_geometry_conjectures.S.transcendence_degree_scalar_tower_le) (h_aeval_invariance_3 : ideal_geometry_conjectures.S.transcendence_degree_aeval_invariance) (term_xwsxkk : is_integral_domain_germ_foundation) (zero_sets_countable_2 : zero_sets_countable) (h_derivation_closure : derivation_closure_property_germ_foundation)
    (nonconst_transcendental : nonconstant_implies_transcendental) (r_ge_four : asymptotic_height_bound) (analytic_approx_3 : analytic_diophantine_approximation) (valuation_power_ratio : polynomial_nor_bound) (hJ1 : abc_analytic_foundation.P.galois_sum_bound) (h_class_poly_exists : abc_analytic_foundation.J.class_polynomial_exists)
    (h_hypothesis_8 : abc_analytic_foundation.J.relation_symmetry_hecke_relation_j_invariant) : base_case_prop := by
  intro h_deriv_bound_5 n K0 hFG T main_structure_valuation_subgroup_factorization a quadratic_form_bound_span g z witt_index_inl h_intro_126 h_min_bound_2 norm_nonneg_z
  classical
  haveI : IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices := term_xwsxkk
  haveI : FaithfulSMul ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)).2
      (algebraMap ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)).injective
  have h_copied := h_min_bound_2
  obtain ⟨-, h_z_in_analytic, hnc, existence_special_eigenvector, -⟩ := h_min_bound_2
  have hasFDeriv_im_of_hasDerivAt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((existence_special_eigenvector t ht).2 i).1
  have hIoo : ∀ s : unit_interval, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  have injective_height := IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)
  let Z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices := fun i => ⟨fun s => z s i, analytic_function_in_subring _ (h_z_in_analytic i).2⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ i s, (Z i : unit_interval → ℂ) s = z s i := fun _ _ => rfl
  let integral_domain_embedding_with_height_bound : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices := fun i => ⟨fun s => ideal_geometry_conjectures.upper_half_part (z s i), analytic_function_in_subring _ (fun t ht =>
    j_function_analytic_at_composition hJ1 _ t ((h_z_in_analytic i).2 t ht) (hasFDeriv_im_of_hasDerivAt t (Set.Ioo_subset_Icc_self ht) i))⟩
  have h_commutator_shift : ∀ i s, (integral_domain_embedding_with_height_bound i : unit_interval → ℂ) s = ideal_geometry_conjectures.upper_half_part (z s i) := fun _ _ => rfl
  let J : Finset (Fin n) :=
    Finset.univ.filter (fun i => ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
  have left_kernel_of_one_minus_eps : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i := fun i => by simp [J]
  have j_nonzero : J ≠ Finset.univ := by
    intro h
    obtain ⟨t, ht, kernel_nonzero⟩ := hnc
    apply kernel_nonzero
    funext i
    exact (left_kernel_of_one_minus_eps i).1 (h ▸ Finset.mem_univ i) t ht
  have h_separated_coords : ∀ i, i ∉ J → ∃ s s' : unit_interval, z s i ≠ z s' i := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [left_kernel_of_one_minus_eps]
    exact continuous_on_unit_interval_implies_constant (h_z_in_analytic i).1 hc
  let respects_quadratic_scaling : Fin n → Fin n → Prop := fun i k =>
    ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part (z t i)) (ideal_geometry_conjectures.upper_half_part (z t k))
  obtain ⟨T1, h_solution_mod, h_t1_prop, h_solution⟩ := finite_coprime_reps_dedekind (Finset.univ \ J) respects_quadratic_scaling
    (fun i k ⟨N, h⟩ => ⟨N, fun t ht => h_hypothesis_8 _ _ _ (h t ht)⟩)
    (fun i => (⟨1, fun t ht => j_invariant_hecke_relation_self (hasFDeriv_im_of_hasDerivAt t ht i)⟩ :
      ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part (z t i)) (ideal_geometry_conjectures.upper_half_part (z t i))))
  have term_efzqdl : Disjoint T1 J := by
    rw [Finset.disjoint_left]
    intro i hi h_not_mem
    exact (Finset.mem_sdiff.1 (h_solution_mod hi)).2 h_not_mem
  have h_nonempty_2 : T1.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
      by_contra h
      push_neg at h
      exact j_nonzero (Finset.eq_univ_of_forall h)
    obtain ⟨k, hk, -⟩ := h_solution i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk⟩
  have h_submodule_pow_le : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part (z t i)) (ideal_geometry_conjectures.upper_half_part (z t k)) :=
    fun i hi k hk hik N hN => h_t1_prop i hi k hk hik ⟨N, hN⟩
  have construction_bound := cardinality_bound_from_independent_subset h_deriv_bound_5 h_derivation_closure r_ge_four analytic_approx_3 h_class_poly_exists hJ1 T main_structure_valuation_subgroup_factorization a quadratic_form_bound_span g z witt_index_inl h_intro_126 h_copied J left_kernel_of_one_minus_eps T1 term_efzqdl
    h_nonempty_2 h_submodule_pow_le Z integral_domain_embedding_with_height_bound one_point_weighted_sum_probabilistic_independence_bounds h_commutator_shift
  haveI : Countable (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) := countability_of_finitely_generated_adjoin_subset K0 hFG witt_index_inl J
  obtain ⟨s0, hs0⟩ := exists_lifting_for zero_sets_countable_2 (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) integral_domain_embedding_with_height_bound
  let x0 : Fin n → ℂ := fun i => ideal_geometry_conjectures.upper_half_part (z s0 i)
  have hiff : ∀ p : MvPolynomial (Fin n) (adjoin_algebraic_closure_with_constants K0 witt_index_inl J), MvPolynomial.aeval x0 p = 0 ↔
      MvPolynomial.aeval (fun i => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_domain_embedding_with_height_bound i)) p = 0 := by
    intro p
    rw [aeval_commutes_with_map_to_complex, aeval_fraction_ring_zero_iff]
    constructor
    · intro h s
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact hs0 p h s
    · intro h
      have h1 := h s0
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at h1
      exact h1
  have adjoin_eval_result := h_aeval_invariance_3 (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (Fin n) x0
    (fun i => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_domain_embedding_with_height_bound i)) hiff ↑T1
  have h_adjoin_result_2 := h_tower_le (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)
    ((fun i => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_domain_embedding_with_height_bound i)) '' ↑T1)
  obtain ⟨I', hI'⟩ :=
    ((AlgebraicIndependent.matroid (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) ℂ).comap x0).exists_isBasis' (↑T1 : Set (Fin n))
  obtain ⟨I, rfl⟩ : ∃ I : Finset (Fin n), (↑I : Set (Fin n)) = I' :=
    ⟨(Set.toFinite I').toFinset, Set.Finite.coe_toFinset _⟩
  have h_subset_t1 : I ⊆ T1 := fun i hi => Finset.mem_coe.1 (hI'.subset (Finset.mem_coe.2 hi))
  have h_card_bound_18 : (I.card : ℕ∞) = ideal_geometry_conjectures.rank_in_subset (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) (x0 '' ↑T1) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hI'.encard_eq_eRk, Matroid.eRk_comap]
    rfl
  have hx_g : ideal_geometry_conjectures.rank_in_subset ℂ ((fun i => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_domain_embedding_with_height_bound i)) '' ↑T1) ≤ (I.card : ℕ∞) :=
    h_adjoin_result_2.trans (adjoin_eval_result.symm.trans h_card_bound_18.symm).le
  have hindep : AlgebraicIndependent (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) (fun i : I => x0 i) := by
    have h := hI'.indep
    rw [Matroid.comap_indep_iff] at h
    exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ k ∈ T1, x0 k ∈ (AlgebraicIndependent.matroid (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) ℂ).closure (x0 '' ↑I) := by
    intro k hk
    have h1 : (↑T1 : Set (Fin n)) ⊆
        ((AlgebraicIndependent.matroid (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) ℂ).comap x0).closure ↑I := by
      rw [hI'.closure_eq_closure]
      exact Matroid.subset_closure _ _ (by simp)
    have h := h1 (Finset.mem_coe.2 hk)
    rw [Matroid.comap_closure_eq] at h
    exact h
  have h_card_bound_11 : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hI0
    obtain ⟨k, hk⟩ := h_nonempty_2
    have h_inv_k_le_h_j : k ∉ J := Finset.disjoint_left.1 term_efzqdl hk
    have has_deriv_component := (r_ge_four (Z k : unit_interval → ℂ) (Z k).2 (fun s => hasFDeriv_im_of_hasDerivAt s (hIoo s) k)).2.2.2.2.2
    obtain ⟨s, s', hss⟩ := has_deriv_component (h_separated_coords k h_inv_k_le_h_j)
    have pred_trace : Transcendental ℂ (integral_domain_embedding_with_height_bound k) := nonconst_transcendental (integral_domain_embedding_with_height_bound k) ⟨s, s', hss⟩
    have h_trace_eq_rank : Transcendental ℂ (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_domain_embedding_with_height_bound k)) :=
      (transcendental_algebraMap_iff injective_height).2 pred_trace
    have hind : (AlgebraicIndependent.matroid ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)).Indep
        {algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_domain_embedding_with_height_bound k)} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact algebraicIndependent_unique_type_iff.mpr h_trace_eq_rank
    have hsub : {algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_domain_embedding_with_height_bound k)} ⊆
        (fun i => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (integral_domain_embedding_with_height_bound i)) '' ↑T1 :=
      Set.singleton_subset_iff.2 ⟨k, hk, rfl⟩
    have h1 := hind.encard_le_eRk_of_subset hsub
    rw [Set.encard_singleton] at h1
    have h2 : (1 : ℕ∞) ≤ (I.card : ℕ∞) := h1.trans hx_g
    rw [hI0] at h2
    exact absurd h2 (by simp)
  have alg_closure_subset : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ adjoin_algebraic_closure_with_constants K0 witt_index_inl J :=
    fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inl hx))
  have h_witt_in_adjoin : ∀ i ∈ J, witt_index_inl i ∈ adjoin_algebraic_closure_with_constants K0 witt_index_inl J := fun i hi =>
    IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, Finset.mem_coe.2 hi, rfl⟩)
  have cardinality_bound_7 : ∀ i ∈ J, x0 i = witt_index_inl i := by
    intro i hi
    show ideal_geometry_conjectures.upper_half_part (z s0 i) = witt_index_inl i
    rw [(left_kernel_of_one_minus_eps i).1 hi s0 (hIoo s0)]
    exact congrFun norm_nonneg_z i
  have halg : ∀ i, x0 i ∈ (AlgebraicIndependent.matroid (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) ℂ).closure (x0 '' ↑I) := by
    intro i
    by_cases h_not_mem : i ∈ J
    · rw [single_limit_set_seq_characterization]
      have hmem : x0 i ∈ IntermediateField.adjoin (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) (x0 '' ↑I) := by
        rw [cardinality_bound_7 i h_not_mem]
        exact IntermediateField.algebraMap_mem _ (⟨witt_index_inl i, h_witt_in_adjoin i h_not_mem⟩ : adjoin_algebraic_closure_with_constants K0 witt_index_inl J)
      exact isAlgebraic_algebraMap
        (⟨x0 i, hmem⟩ : IntermediateField.adjoin (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) (x0 '' ↑I))
    · obtain ⟨k, hk, N, hN⟩ := h_solution i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h_not_mem⟩)
      have h1 : j_related_by_hecke N (x0 k) (x0 i) := h_hypothesis_8 _ _ _ (hN s0 (hIoo s0))
      have h2 := algebraic_over_smaller_adjoin_implies_over_larger (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) alg_closure_subset _ _ (valuation_power_ratio N _ _ h1)
      have h3 : x0 i ∈ (AlgebraicIndependent.matroid (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) ℂ).closure {x0 k} :=
        (single_limit_set_seq_characterization _ _).2 h2
      exact (AlgebraicIndependent.matroid (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) ℂ).closure_subset_closure_of_subset_closure
        (Set.singleton_subset_iff.2 (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation k hk)) h3
  have hF : ∀ F : MvPolynomial (Fin n) (adjoin_algebraic_closure_with_constants K0 witt_index_inl J),
      MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval witt_index_inl F = 0 := by
    intro F hF0
    have cubic_diophantine_bound_for_helper_fn := hs0 F hF0
    let y : ℝ → Fin n → ℂ := fun t i => ideal_geometry_conjectures.upper_half_part (z t i)
    have hc : ContinuousOn y (Set.Icc 0 1) :=
      continuousOn_pi.2 (fun i => j_function_continuous_on_composition hJ1 _ (h_z_in_analytic i).1 (fun t ht => hasFDeriv_im_of_hasDerivAt t ht i))
    have he : (fun t => MvPolynomial.aeval (y t) F) =
        fun t => MvPolynomial.eval (y t) (MvPolynomial.map (algebraMap (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) ℂ) F) := by
      funext t
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    have hyc : ContinuousOn (fun t => MvPolynomial.aeval (y t) F) (Set.Icc 0 1) := by
      rw [he]
      exact (MvPolynomial.continuous_eval _).comp_continuousOn hc
    have h0 := continuous_agreement_on_closed_interval hyc continuousOn_const (fun t ht => cubic_diophantine_bound_for_helper_fn ⟨t, ht⟩) 0 ⟨le_rfl, zero_le_one⟩
    have hxm : witt_index_inl = y 0 := norm_nonneg_z.symm
    exact (congrArg (fun v : Fin n → ℂ => MvPolynomial.aeval v F) hxm).trans h0
  refine ⟨J, T1, I, x0, left_kernel_of_one_minus_eps, j_nonzero, term_efzqdl, ?_, h_submodule_pow_le, h_subset_t1, h_card_bound_11, ?_, (existence_special_eigenvector s0 (hIoo s0)).1, cardinality_bound_7,
    hindep, fun i => (single_limit_set_seq_characterization _ _).1 (halg i), hF⟩
  · intro i hi
    obtain ⟨k, hk, N, hN⟩ := h_solution i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk, N, hN, hN s0 (hIoo s0)⟩
  · have h_norm_le_t : ((J \ main_structure_valuation_subgroup_factorization).image a) ⊆ T := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exact (h_intro_126.2.2.2 j (Finset.mem_sdiff.1 hj).2).1
    have h_analytic_at_3 := Finset.card_le_card h_norm_le_t
    have h1 := construction_bound.trans (add_le_add le_rfl hx_g)
    norm_cast at h1
    omega

end

end ideal_geometry_conjectures.Z.transcendence_degree_tools
