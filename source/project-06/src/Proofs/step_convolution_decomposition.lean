module

public import Proofs.step_function_construction

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
variable {L : Type*} [valued_complete_lattice L]

theorem antitone_inf_sup_inequality {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L} (hu : Antitone u)
    (boolean_component_weight : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  rw [valued_complete_lattice.sup_iInf_distrib boolean_component_weight.directed_ge]
  refine le_iInf fun c => ?_
  rw [sup_comm, valued_complete_lattice.sup_iInf_distrib hu.directed_ge]
  refine le_iInf fun d => iInf_le_of_le (max c d) ?_
  rw [sup_comm]
  exact sup_le_sup (boolean_component_weight (le_max_left c d)) (hu (le_max_right c d))

theorem antitone_finset_sup_inf_exchange {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) : ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s _ ih =>
    simp only [Finset.sup_insert]
    refine (antitone_inf_sup_inequality (hu k) fun c d h => ?_).trans (sup_le_sup_left ih _)
    exact Finset.sup_mono_fun fun j _ => hu j h

structure step_finite_decomposition (x : step_function_structure_entropy_decomposition_determinant L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem sorted_enumeration_exists {x : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), step_finite_decomposition x β := by
  obtain ⟨n, β, strict, top, step⟩ := step_range_finite_decomposition hx
  have none : ∀ a, (∀ i, ¬ a ≤ β i) → x.step a = ⊥ := fun a h => by
    rw [step a]
    simp [h]
  refine ⟨n, β, strict, top, fun a => ?_, fun a ha => none a fun i hi => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · obtain ⟨i, hi, least⟩ := exists_minimal_of_wellFoundedLT (fun i => a ≤ β i) h
      refine .inr ⟨i, hi, le_antisymm ?_ (x.anti hi)⟩
      rw [step a]
      refine iSup₂_le fun j hj => x.anti (strict.monotone ?_)
      rcases le_total i j with h | h
      exacts [h, least hj h]
    · exact .inl (none a (not_exists.1 h))
  · exact ((strict.monotone (Fin.le_last i)).trans_lt ha).not_ge hi

theorem step_finite_decomposition.app_bot {x : step_function_structure_entropy_decomposition_determinant L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : step_finite_decomposition x β) : ∃ a, x.step a = ⊥ :=
  ⟨_, h.high _ (lt_add_one _)⟩

theorem step_finite_decomposition.step_convolution_finite_reduction {x : step_function_structure_entropy_decomposition_determinant L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : step_finite_decomposition x β) (y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_) (Finset.sup_le fun i _ => le_iSup_of_le (β i) le_rfl)
  rcases h.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · rw [e]
    exact (inf_le_inf_left _ (y.anti (sub_le_sub_left hi c))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))

theorem step_antitone_left_limit (y : step_function_structure_entropy_decomposition_determinant L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  exact le_iInf₂ fun a ha => iInf_le_of_le ⟨a + b, lt_sub_iff_add_lt.1 ha⟩ (by simp)

theorem convolution_step_formula_step_convolution_cross_integrals_2 {x : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) (y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    (eval_finset_sum_valuation_height_bounds_5 x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := sorted_enumeration_exists hx
  rw [sum_decomposition_fintype]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (sub_le_sub_right (le_of_lt hc') a)))
  rw [iInf_subtype']
  simp only [h.step_convolution_finite_reduction]
  have : Nonempty (Iio c) := nonempty_Iio.to_subtype
  refine (antitone_finset_sup_inf_exchange (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i c₁ c₂ l => inf_le_inf_left _ (y.anti (sub_le_sub_right (Subtype.coe_le_coe.2 l) _))) _).trans
    (Finset.sup_mono_fun fun i _ => ?_)
  rw [← inf_iInf]
  exact inf_le_inf_left _ (step_antitone_left_limit y c (β i))

theorem step_in_sublattice {S : Sublattice L} {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (eval_finset_sum_valuation_height_bounds_5 x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := sorted_enumeration_exists hx
  obtain ⟨a, ha⟩ := h.app_bot
  rw [convolution_step_formula_step_convolution_cross_integrals_2 hx, h.step_convolution_finite_reduction]
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)

theorem convolution_step_commutative (x y : step_function_structure_entropy_decomposition_determinant L) : eval_finset_sum_valuation_height_bounds_5 x y = eval_finset_sum_valuation_height_bounds_5 y x := by
  have sup_icIci_family : ∀ (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ), ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
    fun x y c => iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])
  ext c
  simp only [sum_decomposition_fintype, (sup_icIci_family x y _).antisymm (sup_icIci_family y x _)]

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
