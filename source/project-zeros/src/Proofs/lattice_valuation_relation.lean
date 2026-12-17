module

public import Proofs.antisymmetric_measure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

variable {x x' : step_function_structure_entropy_decomposition_determinant L}

theorem step_partition_characterization (h : is_orthogonal_pair x x') (z : step_function_structure_entropy_decomposition_determinant L) : good_matrix_predicate x x' z ↔ inner_product_form z x + inner_product_form z x' = 0 := by
  set d : ℝ → ℝ := fun a => inner_product_form (of_submodule (z.step a)) x + inner_product_form (of_submodule (z.step a)) x'
  have e : (fun a => inner_product_form (of_submodule (z.step a)) x - (if a ≤ 0 then x.step_mean else 0)) +
      (fun a => inner_product_form (of_submodule (z.step a)) x' - if a ≤ 0 then x'.step_mean else 0) =ᵐ[volume] d :=
    ae_of_all _ fun a => by simp only [Pi.add_apply, d, antisymmetric_measure_negation h]; split_ifs <;> ring
  have hi : Integrable d := ((inner_product_step_integrable z x).add (inner_product_step_integrable z x')).congr e
  have he : inner_product_form z x + inner_product_form z x' = ∫ a, d a := by
    rw [pairing_integral_formula_orthogonal_pair_lattice_steps z x, pairing_integral_formula_orthogonal_pair_lattice_steps z x',
      ← integral_add (inner_product_step_integrable z x) (inner_product_step_integrable z x')]
    exact integral_congr_ae e
  rw [he]
  constructor
  · intro hk
    rw [show d = fun _ => 0 from funext hk, integral_zero]
  · intro h0 a
    exact ae_eq_of_left_continuous (integrable_ae_eq_of_integral_le hi (integrable_zero ℝ ℝ volume)
      (ae_of_all _ fun a => antipodal_inner_product_nonpos h _) (by simp [h0]))
      ((inner_product_step_left_continuous z x a).add (inner_product_step_left_continuous z x' a)) tendsto_const_nhds

private theorem zero_scalar_identity (x x' : step_function_structure_entropy_decomposition_determinant L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    inner_product_form (of_submodule S) x + inner_product_form (of_submodule S) x' =
      ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have h1 := lattice_meet_integrable S x
  have h2 : Integrable fun a => val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0 :=
    (lattice_meet_integrable S x').comp_neg
  have hae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    rcases (show a ≠ 0 from ha).lt_or_gt with h0 | h0 <;> split_ifs <;> linarith
  refine ⟨(h1.add h2).congr hae, ?_⟩
  rw [inner_product_step_of_set S x, inner_product_step_of_set S x',
    ← integral_neg_eq_self (fun b => val (S ⊓ x'.step b) - if b ≤ 0 then val S else 0) volume,
    ← integral_add h1 h2]
  exact integral_congr_ae hae

private theorem val_additivity_at_zero_measure (h : is_orthogonal_pair x x') (S : L) {a : ℝ} (ha : x.pushforward_measure {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  have hdis : S ⊓ x.step a ⊓ (S ⊓ x'.step (-a)) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans (zero_point_measure_implies_complementary_steps h ha).inf_eq_bot.le)
  have := valued_lattice.val_add_modular (S ⊓ x.step a) (S ⊓ x'.step (-a))
  rw [hdis, valued_complete_lattice.val_bot] at this
  linarith

theorem domination_characterization (h : is_orthogonal_pair x x') (S : L) :
    is_orthogonal_at_level x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨hi, he⟩ := zero_scalar_identity x x' S
  have hle : ∀ᵐ a, val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S ≤ 0 := by
    filter_upwards [atom_measure_vanishes_almost_everywhere x] with a ha
    linarith [val_additivity_at_zero_measure h S ha, valued_lattice.strict.monotone
      (sup_le inf_le_left inf_le_left : S ⊓ x.step a ⊔ S ⊓ x'.step (-a) ≤ S)]
  unfold is_orthogonal_at_level
  rw [he]
  constructor
  · intro h0 a
    have hae := integrable_ae_eq_of_integral_le hi (integrable_zero ℝ ℝ volume) hle (by simp [h0])
    refine tendsto_le_of_ae_le_left (a := a) (f := fun _ => val S)
      (g := fun b => val (S ⊓ x.step b) + val (S ⊓ x'.step (-a))) ?_ tendsto_const_nhds
      ((val_meet_step_left_continuous S x a).add tendsto_const_nhds)
    filter_upwards [hae] with b (hb : _ = (0 : ℝ)) hba
    have := valued_lattice.strict.monotone (inf_le_inf_left S (x'.anti (show -a ≤ -b by linarith)))
    linarith
  · intro boolean_component_weight
    exact integral_eq_zero_of_ae (hle.mono fun a ha => le_antisymm ha (sub_nonneg.2 (boolean_component_weight a)))

theorem equality_characterization (h : is_orthogonal_pair x x') (S : L) : is_orthogonal_at_level x x' S ↔
    ∀ a, x.pushforward_measure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  constructor
  · intro hS a ha
    have boolean_component_weight := (domination_characterization h S).1 hS a
    rw [← val_additivity_at_zero_measure h S ha] at boolean_component_weight
    exact (eq_of_le_of_not_lt (sup_le inf_le_left inf_le_left) fun hlt =>
      (valued_lattice.strict hlt).not_ge boolean_component_weight).symm
  · intro hS
    refine ((zero_scalar_identity x x' S).2.trans (integral_eq_zero_of_ae ?_) :)
    filter_upwards [atom_measure_vanishes_almost_everywhere x] with a ha
    rw [← val_additivity_at_zero_measure h S ha, ← hS a ha, sub_self]; rfl

theorem closed_under_sup_and_inf (h : is_orthogonal_pair x x') {S T : L} (hS : is_orthogonal_at_level x x' S)
    (hT : is_orthogonal_at_level x x' T) : is_orthogonal_at_level x x' (S ⊔ T) ∧ is_orthogonal_at_level x x' (S ⊓ T) := by
  have h1 := submodular_inequality_dual_step_coupling_integrals x S T
  have h2 := submodular_inequality_dual_step_coupling_integrals x' S T
  have h3 := antipodal_inner_product_nonpos h (of_submodule (S ⊔ T))
  have h4 := antipodal_inner_product_nonpos h (of_submodule (S ⊓ T))
  unfold is_orthogonal_at_level at *
  constructor <;> linarith

theorem sublattice_structure (h : is_orthogonal_pair x x') : is_orthogonal_at_level x x' ⊥ ∧ is_orthogonal_at_level x x' ⊤ ∧
    SupClosed {S | is_orthogonal_at_level x x' S} ∧ InfClosed {S | is_orthogonal_at_level x x' S} ∧
    valued_lattice.epsilon_closure {S | is_orthogonal_at_level x x' S} ⊆ {S | is_orthogonal_at_level x x' S} := by
  refine ⟨(equality_characterization h ⊥).2 fun a _ => by simp,
    (equality_characterization h ⊤).2 fun a ha => by rw [top_inf_eq, top_inf_eq, (zero_point_measure_implies_complementary_steps h ha).sup_eq_top],
    fun S hS T hT => (closed_under_sup_and_inf h hS hT).1, fun S hS T hT => (closed_under_sup_and_inf h hS hT).2,
    fun S hS => ?_⟩
  change ∀ ε > 0, ∃ b ∈ {S | is_orthogonal_at_level x x' S}, valued_lattice.D1_lt_d S b < ε at hS
  show inner_product_form (of_submodule S) x + inner_product_form (of_submodule S) x' = 0
  have key : ∀ ε ∈ Ioi (0 : ℝ), |inner_product_form (of_submodule S) x + inner_product_form (of_submodule S) x'| ≤ (norm_from_origin x + norm_from_origin x') * √ε := by
    intro ε hε
    obtain ⟨T, hT, hd⟩ := hS ε hε
    have hT : inner_product_form (of_submodule T) x + inner_product_form (of_submodule T) x' = 0 := hT
    have hs := Real.sqrt_le_sqrt hd.le
    have := mul_le_mul_of_nonneg_left hs (norm_nonneg_normed_cone_structure_3 x)
    have := mul_le_mul_of_nonneg_left hs (norm_nonneg_normed_cone_structure_3 x')
    obtain ⟨a1, a2⟩ := abs_le.1 (lipschitz_bound_dual_step_coupling_integrals S T x)
    obtain ⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound⟩ := abs_le.1 (lipschitz_bound_dual_step_coupling_integrals S T x')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact abs_nonpos_iff.1 (ge_of_tendsto (((continuous_const.mul Real.continuous_sqrt).tendsto' 0 0
    (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall key))

theorem invariant_under_reparametrization (h : is_orthogonal_pair x x') (φ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hφ' : chain_threshold_structure fun a => -φ (-a))
    {S : L} (hS : is_orthogonal_at_level x x' S) : is_orthogonal_at_level (step_function_structure_entropy_decomposition_determinant.comp φ hφ x) (step_function_structure_entropy_decomposition_determinant.comp _ hφ' x') S := by
  rw [domination_characterization (relation_preserved_under_composition_dual_step_coupling_integrals h φ hφ hφ')]
  intro a
  have key : ∀ A B : L, (∀ b, a ≤ φ b → x.step b ≤ A) → (∀ c, φ c ≤ a → x'.step (-c) ≤ B) →
      val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
    intro A B hA hB
    by_cases cubic_diophantine_bound_for_helper_fn : ∀ b, a ≤ φ b
    · rw [inf_eq_left.2 (le_top.trans (x.top.ge.trans (iSup_le fun b => hA b (cubic_diophantine_bound_for_helper_fn b))))]
      linarith [val_nonneg_orthogonal_pair_lattice_steps_3 (S ⊓ B)]
    by_cases hnone : ∀ b, φ b < a
    · rw [inf_eq_left.2 (show S ≤ B from le_top.trans (x'.top.ge.trans
        (iSup_le fun b => by simpa using hB (-b) (hnone (-b)).le)))]
      linarith [val_nonneg_orthogonal_pair_lattice_steps_3 (S ⊓ A)]
    push Not at cubic_diophantine_bound_for_helper_fn hnone
    obtain ⟨index_three, corollary_Q⟩ := cubic_diophantine_bound_for_helper_fn
    obtain ⟨choice_2_aI1_n1_le_k0_2T, hb1⟩ := hnone
    have hbdd : BddBelow {b | a ≤ φ b} := ⟨index_three, fun t (ht : a ≤ φ t) =>
      not_lt.1 fun hlt => by linarith [hφ.mono hlt.le]⟩
    set t := sInf {b | a ≤ φ b}
    have boolean_component_weight := (domination_characterization h S).1 hS
    by_cases ht : a ≤ φ t
    · refine (tendsto_le_of_ae_le_left (a := t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ x.step c) + val (S ⊓ B)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds ((val_meet_step_left_continuous S x t).add tendsto_const_nhds)).trans ?_
      · have hc' : φ c ≤ a := le_of_not_gt fun h' => (csInf_le hbdd (h'.le : a ≤ φ c)).not_gt hc
        linarith [boolean_component_weight c, valued_lattice.strict.monotone (inf_le_inf_left S (hB c hc'))]
      · linarith [valued_lattice.strict.monotone (inf_le_inf_left S (hA _ ht))]
    · refine (tendsto_le_of_ae_le_left (a := -t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ A) + val (S ⊓ x'.step c)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds (tendsto_const_nhds.add (val_meet_step_left_continuous S x' (-t)))).trans ?_
      · obtain ⟨t', ht', htc⟩ := exists_lt_of_csInf_lt ⟨choice_2_aI1_n1_le_k0_2T, hb1⟩ (show t < -c by linarith)
        have := boolean_component_weight (-c)
        rw [neg_neg] at this
        linarith [valued_lattice.strict.monotone (inf_le_inf_left S (hA _ (ht'.trans (hφ.mono htc.le))))]
      · linarith [valued_lattice.strict.monotone (inf_le_inf_left S (hB _ (not_le.1 ht).le))]
  rw [comp_step_formula, comp_step_formula]
  refine key _ _ (fun b hb => le_iSup₂_of_le b hb le_rfl)
    (fun c hc => le_iSup₂_of_le (-c) (by simpa using hc) le_rfl)

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
