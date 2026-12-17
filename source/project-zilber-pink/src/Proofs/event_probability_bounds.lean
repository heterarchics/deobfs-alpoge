module

public import Proofs.empty_module_18

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability
open independent_family_measure

variable {Γ Δ Θ : Type}

theorem density_nonneg_equidistribution_zeta_properties_3 (A : saturation_set → Prop) : 0 ≤ probability_x A := independent_family_measure.density_nonneg_equidistribution_zeta_properties_3 A
theorem probability_at_most_one (A : saturation_set → Prop) : probability_x A ≤ 1 := independent_family_measure.probability_at_most_one A
theorem density_monotone_equidistribution_zeta_properties_3 {A B : saturation_set → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B :=
  measureReal_mono fun ω => h ω
theorem probability_congr {A B : saturation_set → Prop} (h : ∀ ω, A ω ↔ B ω) : probability_x A = probability_x B := independent_family_measure.probability_congr h
theorem prob_of_false {A : saturation_set → Prop} (h : ∀ ω, ¬A ω) : probability_x A = 0 := probability_of_false_event h
theorem prob_of_true : probability_x (fun _ => True) = 1 := probability_of_true_event fun _ => trivial
theorem prob_complement_monotone {A B : saturation_set → Prop} {τ : ℝ} (hB : probability_x (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    probability_x (fun ω => ¬A ω) ≤ τ :=
  (density_monotone_equidistribution_zeta_properties_3 fun ω hA hB => hA (h ω hB)).trans hB
theorem measure_subadditivity_union {A B C : saturation_set → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : probability_x A ≤ probability_x B + probability_x C :=
  (density_monotone_equidistribution_zeta_properties_3 (B := fun ω => B ω ∨ C ω) fun ω hA =>
    not_not.1 fun hn => h ω (hn ∘ Or.inl) (hn ∘ Or.inr) hA).trans (measureReal_union_le _ _)
theorem prob_coupling_bound (Z Z' : saturation_set → Γ) (P : Γ → Prop) :
    probability_x (fun ω => P (Z ω)) ≤ probability_x (fun ω => P (Z' ω)) + probability_x fun ω => Z ω ≠ Z' ω :=
  measure_subadditivity_union fun ω h₁ h₂ h₃ => h₁ (by rwa [← not_not.1 h₂])
theorem prob_coupling_symmetric (Z Z' : saturation_set → Γ) (P : Γ → Prop) :
    |probability_x (fun ω => P (Z ω)) - probability_x fun ω => P (Z' ω)| ≤ probability_x fun ω => Z ω ≠ Z' ω := by
  have h₁ := prob_coupling_bound Z Z' P
  have h₂ := prob_coupling_bound Z' Z P
  rw [probability_congr (B := fun ω => Z ω ≠ Z' ω) fun _ => ne_comm] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem loc_pair_fst_snd {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.pair_height_add h').comp fun c => f c.1 c.2
theorem loc_const (c : Γ) : Loc fun _ : saturation_set => c := ⟨∅, fun _ _ _ => rfl⟩
theorem loc_event_measurable {A : saturation_set → Prop} (h : Loc A) : MeasurableSet {ω | A ω} :=
  independent_family_measure.loc_event_measurable h
theorem prob_partition (A : saturation_set → Prop) {B : saturation_set → Prop} (hB : Loc B) :
    probability_x A = probability_x (fun ω => A ω ∧ B ω) + probability_x fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (loc_event_measurable hB)).symm
theorem prob_law_total {A : saturation_set → Prop} {W : saturation_set → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ}
    (hs : ∀ ω, W ω ∈ s) : probability_x A = ∑ w ∈ s, probability_x fun ω => A ω ∧ W ω = w :=
  (loc_partition_probability hW hA fun ω _ => hs ω).symm.trans
    (Finset.sum_congr rfl fun _ _ => probability_congr fun _ => and_comm)
theorem finite_support_union {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset pair_index_type_entropy_decomposition_determinant, DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) ∧ DependsOn Z' (I : Set pair_index_type_entropy_decomposition_determinant) :=
  two_loc_share_finite_set h h'

theorem loc_implies_indep_trivial {Z : saturation_set → Γ} (h : Loc Z) : Indep Z fun _ => () := by
  refine ⟨h, loc_const (), fun c z => ?_⟩
  rw [probability_of_true_event (A := fun _ => () = z) fun _ => Subsingleton.elim _ _, mul_one]
  exact probability_congr fun _ => and_iff_left (Subsingleton.elim _ _)
theorem indep_of_measurable_right {Z : saturation_set → Γ} {Z' : saturation_set → Δ} {Y : saturation_set → Θ} (h : Indep Z Z') (hY : measurable_wrt Y Z) :
    Indep Y Z' := h.mono hY (Z_independent_of_itself Z')
theorem indep_of_measurable_left {Z : saturation_set → Γ} {Z' : saturation_set → Δ} {Y : saturation_set → Θ} (h : Indep Z Z') (hY : measurable_wrt Y Z') :
    Indep Z Y := h.mono (Z_independent_of_itself Z) hY
theorem indep_joint_probability {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    probability_x (fun ω => P (Z ω) ∧ Z' ω = z) = probability_x (fun ω => P (Z ω)) * probability_x fun ω => Z' ω = z :=
  indep_prob_mul h P (· = z)
theorem indep_expectation_decomposition [Fintype Γ] {E : saturation_set → Γ} {Z : saturation_set → Δ} (hE : proper_analytic_action_data E) (h : Indep E Z)
    (P : Δ → Γ → Prop) : probability_x (fun ω => P (Z ω) (E ω)) = 𝔼 c, probability_x fun ω => P (Z ω) c := by
  rw [prob_law_total (loc_pair_fst_snd h.2.1 hE.1 P) hE.1 (s := Finset.univ) fun _ => Finset.mem_univ _,
    Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [probability_congr (A := fun ω => P (Z ω) (E ω) ∧ E ω = c) (B := fun ω => P (Z ω) c ∧ E ω = c)
    fun ω => and_congr_left fun e => by rw [e], indep_joint_probability h.symm (fun z => P z c) c, hE.2 c,
    mul_one_div]
open Classical in
theorem uniform_probability_expectation [Fintype Γ] {E : saturation_set → Γ} (hE : proper_analytic_action_data E) (P : Γ → Prop) :
    probability_x (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [indep_expectation_decomposition hE (loc_implies_indep_trivial hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  split_ifs with hc; exacts [probability_of_true_event fun _ => hc, probability_of_false_event fun _ => hc]
open Classical in
theorem indep_predicate_probability_bound [Fintype Γ] {E : saturation_set → Γ} {Z : saturation_set → Δ} (hE : proper_analytic_action_data E) (h : Indep E Z)
    (P : Δ → Γ → Prop) {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    probability_x (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  obtain ⟨s, hs⟩ := local_variable_finite_range h.2.1
  set t := s.filter fun z => ∃ ω, Z ω = z
  have ht : ∀ ω, Z ω ∈ t := fun ω => Finset.mem_filter.2 ⟨hs ω, ω, rfl⟩
  rw [indep_expectation_decomposition hE h, Finset.expect_eq_sum_div_card, Finset.card_univ]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun c _ => (loc_expectation_finite_sum h.2.1 (fun z => P z c) ht).trans
    (Finset.sum_filter _ _), Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun z => m * probability_x fun ω => Z ω = z) fun z hz => ?_).trans_eq
    (by rw [← Finset.mul_sum, prob_sums_to_one h.2.1 ht, mul_one])
  obtain ⟨ω, rfl⟩ := (Finset.mem_filter.1 hz).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm ω) (density_nonneg_equidistribution_zeta_properties_3 _)

open Classical in
private theorem perm_relabel_disagreement {X : Type} [Fintype X] (k : X → Δ) (f f' : X → Γ) :
    ∃ (e : Equiv.Perm X) (A : Set (Δ × Γ)), (∀ x, k (e x) = k x) ∧
      holomorphic_function.probability_x (fun x => f x ≠ f' (e x)) =
        holomorphic_function.probability_x (fun x => (k x, f' x) ∈ A) - holomorphic_function.probability_x fun x => (k x, f x) ∈ A := by
  let D (e : Equiv.Perm X) := Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  have : Nonempty {e : Equiv.Perm X // ∀ x, k (e x) = k x} := ⟨⟨1, fun _ => rfl⟩⟩
  obtain ⟨⟨e, ke⟩, he⟩ := Finite.exists_min fun e : {e : Equiv.Perm X // ∀ x, k (e x) = k x} =>
    (D e.1).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, k x = k y → f' (e x) ≠ f y := fun x hx y hy hk eq => by
    refine (he ⟨e * Equiv.swap x y, fun z => ?_⟩).not_gt
      (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => (mem _ y).1 (sub hy) ?_⟩)
    · rw [Equiv.Perm.mul_apply, ke, Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> [simp [h₁, hk]; simp [h₂, hk]; rfl]
    · rcases eq_or_ne z x with rfl | hzx
      · exact hx
      rcases eq_or_ne z y with rfl | hzy
      · exact hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, eq]
  let A : Set (Δ × Γ) := (fun x => (k x, f' (e x))) '' (D e : Set X)
  have split : (Finset.univ.filter fun x => (k (e x), f' (e x)) ∈ A) =
      D e ∪ Finset.univ.filter fun x => (k x, f x) ∈ A := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter_univ, ke]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have disjoint_spans_preserved : Disjoint (D e) (Finset.univ.filter fun x => (k x, f x) ∈ A) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key y hy x hx (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  refine ⟨e, A, ke, ?_⟩
  rw [← card_invariant_under_equiv_independent_family_measure e fun x => (k x, f' x) ∈ A, eq_sub_iff_add_eq]
  unfold holomorphic_function.probability_x
  rw [← add_div, ← Nat.cast_add]; congr 2
  convert (Finset.card_union_of_disjoint disjoint_spans_preserved).symm.trans (congrArg Finset.card split.symm)
open Classical in
theorem local_approximation_transfer_modular_update_probability {Z : saturation_set → Δ} {V V' : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), probability_x (fun ω => (Z ω, V ω) ∈ A) - probability_x (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : equiv_relabeling_as_monodromy_matrix, loc_action k Z = Z ∧ probability_x (fun ω => loc_action k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI⟩ := one_point_weighted_sum_probabilistic_independence_bounds.pair_height_add (hV.pair_height_add hV')
  have single_derivation : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg Prod.fst (hI e)
  have formal_derivative_lift : DependsOn V (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg (·.2.1) (hI e)
  have h_depends_on_8 : DependsOn V' (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg (·.2.2) (hI e)
  obtain ⟨e, A, ke, he⟩ := perm_relabel_disagreement (fun x => Z (extend_2 I x)) (fun x => V' (extend_2 I x))
    fun x => V (extend_2 I x)
  obtain ⟨g, hg, act⟩ := frame_sum_equiv_move I e
  let k : equiv_relabeling_as_monodromy_matrix := ⟨g, I, hg⟩
  have tg : ∀ ω, coordinate_projection_probabilistic_independence_bounds I (g ω) = e (coordinate_projection_probabilistic_independence_bounds I ω) := fun ω => funext (act ω)
  have keep : ∀ ω, Z (g ω) = Z ω := fun ω => by rw [← depends_on_preserved_under single_derivation (g ω), tg, ke, depends_on_preserved_under single_derivation]
  have dep : DependsOn (fun ω => V' ω ≠ V (g ω)) (I : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' eq => by
    have : coordinate_projection_probabilistic_independence_bounds I ω = coordinate_projection_probabilistic_independence_bounds I ω' := funext fun n => eq n n.2
    show (V' ω ≠ V (g ω)) = (V' ω' ≠ V (g ω'))
    rw [h_depends_on_8 eq, ← depends_on_preserved_under formal_derivative_lift (g ω), ← depends_on_preserved_under formal_derivative_lift (g ω'), tg, tg, this]
  have dA : ∀ W : saturation_set → Γ, DependsOn W (I : Set pair_index_type_entropy_decomposition_determinant) →
      DependsOn (fun ω => (Z ω, W ω) ∈ A) (I : Set pair_index_type_entropy_decomposition_determinant) :=
    fun W determinant_explicit_formula _ _ e => congrArg (· ∈ A) (Prod.ext (single_derivation e) (determinant_explicit_formula e))
  refine ⟨k, funext fun ω => by simpa [k] using (keep (g.symm ω)).symm, ?_⟩
  have eq : (fun ω => loc_action k V' ω ≠ V ω) = loc_action k fun ω => V' ω ≠ V (g ω) :=
    funext fun ω => by simp [k]
  refine le_trans (le_of_eq ?_) (h A)
  rw [eq, prob_action_invariant k ⟨I, dep⟩, prob_eq_finite_sum dep, prob_eq_finite_sum (dA V formal_derivative_lift), prob_eq_finite_sum (dA V' h_depends_on_8), approx_probability,
    approx_probability, approx_probability, ← he]
  exact congrArg holomorphic_function.probability_x (funext fun x => by rw [← depends_on_preserved_under formal_derivative_lift (g _), tg, left_inverse_of])
theorem exists_independent_complement_rename [Fintype Γ] [Nonempty Γ] {Z : saturation_set → Δ} {V : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hV : Loc V)
    {τ : ℝ} (h : ∀ A : Set (Δ × Γ),
      probability_x (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, probability_x fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : saturation_set → Γ, proper_analytic_action_data E ∧ Indep E Z ∧ probability_x (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E₀, u₀, i₀⟩ := integer_module_rank_bound Γ one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨k, hk, hτ⟩ := local_approximation_transfer_modular_update_probability one_point_weighted_sum_probabilistic_independence_bounds hV u₀.1 (V' := E₀) (τ := τ) fun A => by
    rw [indep_expectation_decomposition u₀ i₀ fun z c => (z, c) ∈ A]; linarith [h A]
  exact ⟨loc_action k E₀, u₀.loc_action k, hk ▸ i₀.loc_action k, hτ⟩
theorem independent_swap_inequality [Fintype Γ] [Nonempty Γ] {L L' : saturation_set → Δ} {V E : saturation_set → Γ} (hL : Loc L)
    (hV : Loc V) (hE : proper_analytic_action_data E) (hi : Indep E L') : ∃ E' : saturation_set → Γ, proper_analytic_action_data E' ∧ Indep E' L ∧
      probability_x (fun ω => E' ω ≠ V ω) ≤ probability_x (fun ω => E ω ≠ V ω) + 2 * probability_x fun ω => L ω ≠ L' ω := by
  refine exists_independent_complement_rename hL hV fun A => ?_
  have h₁ := prob_coupling_bound (fun ω => (L ω, V ω)) (fun ω => (L' ω, E ω)) (· ∈ A)
  have h₂ := measure_subadditivity_union (A := fun ω => (L ω, V ω) ≠ (L' ω, E ω)) (B := fun ω => L ω ≠ L' ω)
    (C := fun ω => E ω ≠ V ω) fun ω h₁ h₂ h => h (by rw [not_not.1 h₁, not_not.1 h₂])
  have h₃ : probability_x (fun ω => (L' ω, E ω) ∈ A) ≤
      (𝔼 c : Γ, probability_x fun ω => (L ω, c) ∈ A) + probability_x fun ω => L ω ≠ L' ω := by
    rw [indep_expectation_decomposition hE hi fun z c => (z, c) ∈ A, ← Fintype.expect_const (ι := Γ)
      (probability_x fun ω => L ω ≠ L' ω), ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun c _ => (prob_coupling_bound L' L fun z => (z, c) ∈ A).trans_eq
      (by rw [probability_congr (A := fun ω => L' ω ≠ L ω) (B := fun ω => L ω ≠ L' ω) fun _ => ne_comm])
  linarith
theorem independent_extension_with_bound [Fintype Γ] {Z : saturation_set → Δ} {V E₀ : saturation_set → Γ} (hV : Loc V) (h₀ : proper_analytic_action_data E₀)
    (hi : Indep E₀ Z) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (E : saturation_set → Γ) (U : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I U ∧ proper_analytic_action_data E ∧ Indep E Z ∧
      probability_x (fun ω => E ω ≠ V ω) ≤ probability_x (fun ω => E₀ ω ≠ V ω) ∧ measurable_wrt E (pair_height_add (pair_height_add Z V) (coordinate_projection_probabilistic_independence_bounds U)) := by
  have hP : Loc (pair_height_add Z V) := hi.2.1.pair_height_add hV
  obtain ⟨K, hK⟩ := id hP
  have cond : conditionally_independent (pair_height_add Z V) E₀ (pair_height_add Z V) := ⟨hP, h₀.1, hP, fun c z e => by
    by_cases hce : c = e
    · subst hce; rw [mul_comm]; congr 1 <;> exact probability_congr fun _ => by tauto
    · rw [prob_of_false (A := fun ω => pair_height_add Z V ω = c ∧ E₀ ω = z ∧ pair_height_add Z V ω = e)
        fun ω h => hce (h.1.symm.trans h.2.2), zero_mul,
        prob_of_false (A := fun ω => pair_height_add Z V ω = c ∧ pair_height_add Z V ω = e)
          fun ω h => hce (h.1.symm.trans h.2), zero_mul]⟩
  obtain ⟨g, U, hd, hg, hf⟩ := cond.equiv_basis_exists (Z_independent_of_itself _)
    (hK.mono (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := I))))
  have h_u_mem_2 : loc_action g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have hgV : loc_action g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨loc_action g E₀, U, Finset.disjoint_of_subset_left Finset.subset_union_right hd, h₀.loc_action g,
    h_u_mem_2 ▸ hi.loc_action g, le_of_eq ?_, hf⟩
  conv_lhs => rw [← hgV]
  exact prob_action_invariant g (loc_pair_fst_snd h₀.1 hV (· ≠ ·))

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability
