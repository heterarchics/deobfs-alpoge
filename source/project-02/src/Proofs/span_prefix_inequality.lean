import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.approximate_basis_existence

open Module reduced_basis_valuation
open scoped NNReal

theorem partial_sums_max_bound (s : ℕ → ℝ) (n : ℕ) (k c : ℝ) (hc : 0 ≤ c)
    (hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + c)
    (hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k) :
    ∑ i ∈ Finset.range n, max 0 (s i) ≤ k + n * n * c := by
  classical
  by_cases h : ∃ j, j < n ∧ s j < 0
  · have hj : Nat.find h < n ∧ s (Nat.find h) < 0 := Nat.find_spec h
    set j := Nat.find h
    have hlt : ∀ i < j, 0 ≤ s i := fun i hi => by
      have := Nat.find_min h hi
      push Not at this
      exact this (hi.trans hj.1)
    have size_bound_3 : ∀ i, j ≤ i → i < n → s i ≤ s j + ((i - j : ℕ) : ℝ) * c := by
      intro i hji
      induction i, hji using Nat.le_induction with
      | base => intro _; simp
      | succ i hji ih =>
        intro opaque_X_property_from_group_data
        have h1 := hmono i opaque_X_property_from_group_data
        have h2 := ih (by omega)
        have h3 : ((i + 1 - j : ℕ) : ℝ) = ((i - j : ℕ) : ℝ) + 1 := by
          rw [show i + 1 - j = (i - j) + 1 by omega]; push_cast; ring
        rw [h3]; linarith
    rw [← Finset.sum_range_add_sum_Ico _ hj.1.le]
    have h1 : ∑ i ∈ Finset.range j, max 0 (s i) = ∑ i ∈ Finset.range j, s i :=
      Finset.sum_congr rfl fun i hi => max_eq_right (hlt i (Finset.mem_range.1 hi))
    have h2 : ∑ i ∈ Finset.Ico j n, max 0 (s i) ≤ ∑ _i ∈ Finset.Ico j n, (n * c : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hji, opaque_X_property_from_group_data⟩ := Finset.mem_Ico.1 hi
      have hg := size_bound_3 i hji opaque_X_property_from_group_data
      have hb : ((i - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i - j ≤ n)
      have hb' := mul_le_mul_of_nonneg_right hb hc
      exact max_le (by positivity) (by linarith [hj.2])
    have h3 : ∑ _i ∈ Finset.Ico j n, (n * c : ℝ) ≤ n * (n * c) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 := hpre j hj.1.le
    rw [h1]
    nlinarith
  · push Not at h
    have h1 : ∑ i ∈ Finset.range n, max 0 (s i) = ∑ i ∈ Finset.range n, s i :=
      Finset.sum_congr rfl fun i hi => max_eq_right (h i (Finset.mem_range.1 hi))
    rw [h1]
    have h2 := hpre n le_rfl
    have h3 : 0 ≤ (n : ℝ) * n * c := by positivity
    linarith

theorem range_eq_image_prefix {V : Type} (e : ℕ → V) (i : ℕ) : Set.range (fun j : Fin i => e j) = e '' {j | j < i} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, j.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

variable (Ω) in
def span_prefix (e : ℕ → V) (i : ℕ) : Submodule Ω V := Submodule.span Ω (e '' {j | j < i})

theorem span_prefix_zero_is_bot (e : ℕ → V) : span_prefix Ω e 0 = ⊥ := by simp [span_prefix]

theorem span_prefix_succ (e : ℕ → V) (i : ℕ) : span_prefix Ω e (i + 1) = span_prefix Ω e i ⊔ Ω ∙ e i := by
  have : e '' {j | j < i + 1} = insert (e i) (e '' {j | j < i}) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact Or.inr ⟨j, h, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, Nat.lt_succ_self i, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  rw [span_prefix, span_prefix, this, Submodule.span_insert, sup_comm]

theorem span_prefix_monotone (e : ℕ → V) {i j : ℕ} (h : i ≤ j) : span_prefix Ω e i ≤ span_prefix Ω e j :=
  Submodule.span_mono (Set.image_mono fun _ hx => lt_of_lt_of_le hx h)

theorem span_prefix_congr {e e' : ℕ → V} {i : ℕ} (h : ∀ j < i, e j = e' j) : span_prefix Ω e i = span_prefix Ω e' i := by
  simp only [span_prefix]
  congr 1
  exact Set.image_congr fun j hj => h j hj

theorem span_prefix_le_of_members {e : ℕ → V} {i : ℕ} {W : Submodule Ω V} (h : ∀ j < i, e j ∈ W) : span_prefix Ω e i ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact h j hj)

theorem span_prefix_rank_of_independent {e : ℕ → V} {i : ℕ} (h : LinearIndependent Ω (fun j : Fin i => e j)) :
    finrank Ω (span_prefix Ω e i) = i := by
  rw [span_prefix, ← range_eq_image_prefix, finrank_span_eq_card h, Fintype.card_fin]

theorem linear_independent_prefix {e : ℕ → V} {i m : ℕ} (h : LinearIndependent Ω (fun j : Fin m => e j)) (hi : i ≤ m) :
    LinearIndependent Ω (fun j : Fin i => e j) :=
  h.comp (Fin.castLE hi) (Fin.castLE_injective hi)

theorem approximate_greedy_independent_extension (W : Submodule Ω V) [FiniteDimensional Ω W] (d : Submodule Ω V → ℝ) (k δ : ℝ)
    (hk : ∀ U ≤ W, d U ≤ k) (hδ : 0 < δ) : ∀ m ≤ finrank Ω W, ∃ e : ℕ → V, (∀ i < m, e i ∈ W) ∧
      LinearIndependent Ω (fun i : Fin m => e i) ∧
      ∀ i < m, ∀ v ∈ W, v ∉ span_prefix Ω e i → d (span_prefix Ω e i ⊔ Ω ∙ v) ≤ d (span_prefix Ω e (i + 1)) + δ := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨0, by simp, linearIndependent_empty_type, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨e, hW, hli, hmax⟩ := ih (by omega)
    have h_w_bound_2 : span_prefix Ω e m ≤ W := span_prefix_le_of_members hW
    have hlt : span_prefix Ω e m < W := by
      refine lt_of_le_of_ne h_w_bound_2 fun h => ?_
      have := span_prefix_rank_of_independent hli
      rw [h] at this
      omega
    obtain ⟨v₀, exists_lt_elem, exists_lt_witness⟩ := SetLike.exists_of_lt hlt
    let S : Set ℝ := {x | ∃ v ∈ W, v ∉ span_prefix Ω e m ∧ x = d (span_prefix Ω e m ⊔ Ω ∙ v)}
    have hS : S.Nonempty := ⟨_, v₀, exists_lt_elem, exists_lt_witness, rfl⟩
    have h_exists_bound : BddAbove S := ⟨k, by
      rintro _ ⟨v, frame_derivative_formula, -, rfl⟩
      exact hk _ (sup_le h_w_bound_2 ((Submodule.span_singleton_le_iff_mem _ _).2 frame_derivative_formula))⟩
    obtain ⟨_, ⟨v, h_t_sub, h_exists_poly, rfl⟩, frame_derivative_formula⟩ := exists_lt_of_lt_csSup hS (sub_lt_self (sSup S) hδ)
    have germ_weighted_count : ∀ i < m, Function.update e m v i = e i := fun i hi =>
      Function.update_of_ne (Nat.ne_of_lt hi) _ _
    have hnew : Function.update e m v m = v := Function.update_self _ _ _
    have hpre : ∀ i ≤ m, span_prefix Ω (Function.update e m v) i = span_prefix Ω e i := fun i hi =>
      span_prefix_congr fun j hj => germ_weighted_count j (by omega)
    refine ⟨Function.update e m v, fun i hi => ?_, ?_, fun i hi u hu hnot => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [germ_weighted_count i hi]; exact hW i hi
      · rw [hnew]; exact h_t_sub
    · have h_sum_elim_eq_2 : (fun i : Fin (m + 1) => Function.update e m v i) =
          Fin.snoc (fun i : Fin m => e i) v := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact germ_weighted_count i i.2
      rw [h_sum_elim_eq_2]
      refine linearIndependent_finSnoc.2 ⟨hli, ?_⟩
      rw [range_eq_image_prefix]
      exact h_exists_poly
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hpre i hi.le] at hnot ⊢
        rw [hpre (i + 1) hi]
        exact hmax i hi u hu hnot
      · rw [hpre i le_rfl] at hnot ⊢
        rw [span_prefix_succ, hpre i le_rfl, hnew]
        have := le_csSup h_exists_bound ⟨u, hu, hnot, rfl⟩
        linarith

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.approximate_basis_existence

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.approximate_basis_existence

open Module reduced_basis_valuation
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem basis_element_in_submodule (U : Submodule Ω V) (j : Fin (finrank Ω U)) : lift_to_extended_index U j ∈ U := by
  unfold lift_to_extended_index
  split_ifs <;> simp

theorem valuation_cong_on_submodule {ν ν' : ring_hom_data L t → V → ℝ≥0} {U : Submodule Ω V}
    (h : ∀ b, ∀ x ∈ U, ν b x = ν' b x) : volume_of_submodule ν U = volume_of_submodule ν' U := by
  unfold volume_of_submodule atom_2
  congr 1
  funext b
  congr 2
  funext g
  exact Finset.prod_congr rfl fun i _ =>
    h b _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (basis_element_in_submodule U j))

theorem norm_bot_eq_zero (extended_model : integral_valuation_structure L t) (ν : ring_hom_data L t → V → ℝ≥0) : volume_of_submodule ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V) (b : ring_hom_data L t), r = 0 → atom_2 Ω (ν b) e = 1 := by
    rintro r e b rfl
    simp [atom_2]
  calc volume_of_submodule ν (⊥ : Submodule Ω V) = step_mean (fun b : ring_hom_data L t => neg_log (b.1 1)) := by
        unfold volume_of_submodule
        congr 1
        funext b
        rw [h _ _ b (finrank_bot Ω V), map_one]
    _ = 0 := (extended_model.product 1 one_ne_zero).2

theorem valuation_independent_of_intermediate_submodule {V' : Type} [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0) (f : V →ₗ[Ω] V')
    {W₁ W₂ : Submodule Ω V} (h12 : W₁ ≤ W₂) (hk : W₂ ⊓ LinearMap.ker f ≤ W₁) {y : V'}
    (hy : y ∈ W₁.map f) : derivation_quotient_rule_derivation_quotient_extension ν f W₁ y = derivation_quotient_rule_derivation_quotient_extension ν f W₂ y := by
  obtain ⟨w, hw, rfl⟩ := hy
  unfold derivation_quotient_rule_derivation_quotient_extension
  congr 1
  ext s
  constructor
  · rintro ⟨v, frame_derivative_formula, hfv, rfl⟩
    exact ⟨v, h12 frame_derivative_formula, hfv, rfl⟩
  · rintro ⟨v, frame_derivative_formula, hfv, rfl⟩
    refine ⟨v, ?_, hfv, rfl⟩
    have : v - w ∈ W₂ ⊓ LinearMap.ker f :=
      Submodule.mem_inf.2 ⟨W₂.sub_mem frame_derivative_formula (h12 hw), LinearMap.mem_ker.2 (by rw [map_sub, hfv, sub_self])⟩
    simpa using W₁.add_mem (hk this) hw

theorem chain_antitone (la : combined_axioms_bundle) (hb : transcendental_extension_setup L t) {ν : ring_hom_data L t → V → ℝ≥0} {W : Submodule Ω V}
    (hA : admissible_norm ν W) {δ : ℝ} (hδ : 0 < δ) {e : ℕ → V} {i : ℕ} (hW : span_prefix Ω e (i + 1 + 1) ≤ W)
    (hli : LinearIndependent Ω (fun j : Fin (i + 1 + 1) => e j))
    (hmax : ∀ v ∈ W, v ∉ span_prefix Ω e i → volume_of_submodule ν (span_prefix Ω e i ⊔ Ω ∙ v) ≤ volume_of_submodule ν (span_prefix Ω e (i + 1)) + δ) :
    volume_of_submodule ν (span_prefix Ω e (i + 1 + 1)) - volume_of_submodule ν (span_prefix Ω e (i + 1)) ≤
      volume_of_submodule ν (span_prefix Ω e (i + 1)) - volume_of_submodule ν (span_prefix Ω e i) + 4 * δ := by
  set A := span_prefix Ω e i
  set A₂ := span_prefix Ω e (i + 1 + 1)
  have h_span_le_2 : A ≤ A₂ := span_prefix_monotone e (by omega)
  have D := la.degree L Ω t hb V (V ⧸ A) V
  have D' := la.degree L Ω t hb (V ⧸ A) V V
  have hA₂ : admissible_norm ν A₂ := D.sub ν W A₂ hA hW
  have existence_of_differentiable_determinant_function : A₂ ⊓ LinearMap.ker A.mkQ = A := by rw [Submodule.ker_mkQ]; exact inf_eq_right.2 h_span_le_2
  obtain ⟨hq, total_coeff_degree⟩ := D.derivation_quotient_well_defined_derivation_quotient_extension ν A.mkQ A₂ hA₂
  rw [existence_of_differentiable_determinant_function] at total_coeff_degree
  have : FiniteDimensional Ω A₂ := FiniteDimensional.span_of_finite Ω ((Set.finite_lt_nat _).image e)
  have hfin : finrank Ω (A₂.map A.mkQ) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (A.mkQ.domRestrict A₂)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe h_span_le_2).finrank_eq, span_prefix_rank_of_independent hli,
      span_prefix_rank_of_independent (linear_independent_prefix hli (by omega))] at h
    omega
  have kernel_nonzero : A₂.map A.mkQ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfin
    omega
  obtain ⟨y, hy, hy0, h_j_bound_5⟩ := D'.small _ _ δ hq kernel_nonzero hδ
  obtain ⟨v, h_witness_67, rfl⟩ := hy
  have h_exists_poly : v ∉ A := fun h => hy0 (by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h)
  have h_t_sub : v ∈ W := hW h_witness_67
  have h_wronskian_vanish : A ⊔ Ω ∙ v ≤ W := sup_le (h_span_le_2.trans hW) ((Submodule.span_singleton_le_iff_mem _ _).2 h_t_sub)
  have sup_le_a2 : A ⊔ Ω ∙ v ≤ A₂ := sup_le h_span_le_2 ((Submodule.span_singleton_le_iff_mem _ _).2 h_witness_67)
  have hB : admissible_norm ν (A ⊔ Ω ∙ v) := D.sub ν W _ hA h_wronskian_vanish
  obtain ⟨-, pairing_eq_n⟩ := D.derivation_quotient_well_defined_derivation_quotient_extension ν A.mkQ _ hB
  have h_lin_bound : (A ⊔ Ω ∙ v) ⊓ LinearMap.ker A.mkQ = A := by
    rw [Submodule.ker_mkQ]; exact inf_eq_right.2 le_sup_left
  rw [h_lin_bound] at pairing_eq_n
  have h_map_eq_pb : (A ⊔ Ω ∙ v).map A.mkQ = Ω ∙ A.mkQ v := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span, Set.image_singleton]
  have hcong : volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) A.mkQ (A ⊔ Ω ∙ v)) ((A ⊔ Ω ∙ v).map A.mkQ) =
      volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) A.mkQ A₂) ((A ⊔ Ω ∙ v).map A.mkQ) :=
    valuation_cong_on_submodule fun b y hy => valuation_independent_of_intermediate_submodule (ν b) A.mkQ sup_le_a2 (by rw [existence_of_differentiable_determinant_function]; exact le_sup_left) hy
  rw [h_map_eq_pb] at hcong
  obtain ⟨-, has_deriv_at_smul_single⟩ := D'.line _ _ (A.mkQ v) hq (Submodule.mem_map_of_mem h_witness_67) hy0
  rw [h_map_eq_pb] at pairing_eq_n
  have h2 : ((finrank Ω (A₂.map A.mkQ) : ℕ) : ℝ) = 2 := by rw [hfin]; norm_num
  rw [h2, total_coeff_degree] at h_j_bound_5
  have hm := hmax v h_t_sub h_exists_poly
  linarith

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.approximate_basis_existence

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation approximate_basis_existence
open scoped NNReal

theorem implication_a_to_f_established : scheme_structure_implies_approximate_basis := by
  intro extended_scheme_structure_instance L Ω _ _ _ t hb V _ _ ν W k ε hA hk hε
  have la := extended_scheme_structure_instance.combined_axioms
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, he, -⟩ := hA
    rw [← he]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  set n := finrank Ω W
  set δ := ε / (4 * ((n : ℝ) * n + 1)) with h_det_eq_8
  have hδ : 0 < δ := by positivity
  obtain ⟨e, euler_eval_in_span, hli, hmax⟩ := approximate_greedy_independent_extension W (volume_of_submodule ν) k δ hk hδ n le_rfl
  have h_span_prefix_le : ∀ j ≤ n, span_prefix Ω e j ≤ W := fun j hj => span_prefix_le_of_members fun i hi => euler_eval_in_span i (by omega)
  refine ⟨n, fun i => e i, hli, ?_, ?_⟩
  · rw [range_eq_image_prefix]
    exact Submodule.eq_of_le_of_finrank_eq (h_span_prefix_le n le_rfl) (span_prefix_rank_of_independent hli)
  · have h_zero_locus_prop : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j ≤ i} = e '' {j | j < (i : ℕ) + 1} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.1 hj), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) + 1 := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.le_iff_val_le_val.2 (show j ≤ (i : ℕ) by omega), rfl⟩
    have h_image_set : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j < i} = e '' {j | j < (i : ℕ)} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Fin.lt_def.1 hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.lt_def.2 (show j < (i : ℕ) by omega), rfl⟩
    have reduce_polynomial_identity_to_S : ∀ i : Fin n, borel_step (Ω := Ω) ν (fun j : Fin n => e j) i =
        volume_of_submodule ν (span_prefix Ω e ((i : ℕ) + 1)) - volume_of_submodule ν (span_prefix Ω e i) := by
      intro i
      simp only [borel_step]
      rw [h_zero_locus_prop, h_image_set]
      rfl
    let s : ℕ → ℝ := fun i => volume_of_submodule ν (span_prefix Ω e (i + 1)) - volume_of_submodule ν (span_prefix Ω e i)
    have hsum : ∑ i, max 0 (borel_step (Ω := Ω) ν (fun j : Fin n => e j) i) =
        ∑ i ∈ Finset.range n, max 0 (s i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => max 0 (s i)) n]
      exact Finset.sum_congr rfl fun i _ => by rw [reduce_polynomial_identity_to_S i]
    have hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + 4 * δ := fun i hi =>
      chain_antitone la hb hA hδ (h_span_prefix_le _ (by omega)) (linear_independent_prefix hli (by omega)) (hmax i (by omega))
    have hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k := by
      intro j hj
      rw [Finset.sum_range_sub (fun i => volume_of_submodule ν (span_prefix Ω e i)) j, span_prefix_zero_is_bot,
        norm_bot_eq_zero (la.mean L Ω t hb) ν, sub_zero]
      exact hk _ (h_span_prefix_le j hj)
    have hbound := partial_sums_max_bound s n k (4 * δ) (by positivity) hmono hpre
    have h4 : 4 * δ * ((n : ℝ) * n + 1) = ε := by
      rw [h_det_eq_8]
      field_simp
    have h5 : (n : ℝ) * n * (4 * δ) = ε - 4 * δ := by rw [← h4]; ring
    rw [hsum]
    linarith

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
