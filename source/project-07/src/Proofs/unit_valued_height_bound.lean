module
public import Proofs.derivation_height_basis

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2
open NumberField bounded_height_framework.V

variable {k L F : Type} [Field k] [Field L] [Algebra k L] [Field F] [NumberField F]

open Classical in
private def filter_unit_valued_elements (z : valuation_data_diophantine_approximation_framework_2 L F) (S Ξ : Finset L) (w : FinitePlace F) : Finset L :=
  Ξ.filter fun u => (∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1

private lemma filter_unit_valued_membership {z : valuation_data_diophantine_approximation_framework_2 L F} {S Ξ : Finset L} {w : FinitePlace F} {u : L} :
    u ∈ filter_unit_valued_elements z S Ξ w ↔ u ∈ Ξ ∧ ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) := by
  classical
  unfold filter_unit_valued_elements
  rw [Finset.mem_filter]

private lemma filter_unit_valued_nonempty {z : valuation_data_diophantine_approximation_framework_2 L F} {S Ξ : Finset L} {w : FinitePlace F} (h_stabilizer_3 : Ξ.Nonempty)
    (hunit : (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ, w (z.val u) = 1) : (filter_unit_valued_elements z S Ξ w).Nonempty := by
  by_cases hS : ∀ c ∈ S, w (z.val c) = 1
  · obtain ⟨u, hu, hw⟩ := hunit hS
    exact ⟨u, filter_unit_valued_membership.2 ⟨hu, fun _ => hw⟩⟩
  · obtain ⟨u, hu⟩ := h_stabilizer_3
    exact ⟨u, filter_unit_valued_membership.2 ⟨hu, fun h => absurd h hS⟩⟩

theorem derivation_height_bound_existence_result : derivation_height_bound_existence := by
  intro k L F _ _ _ _ _ M _ D z S Ξ E h_stabilizer_3 house_zero_eq_zero_house_function_and_theta_polynomials hunit h_j_bound_2
  classical
  choose a ha using fun i (v : InfinitePlace F) =>
    Finset.exists_mem_eq_sup' (h_stabilizer_3 i) (fun u => v (z.val (D i u / u)))
  choose b hb using fun i (w : FinitePlace F) =>
    Finset.exists_mem_eq_sup' (filter_unit_valued_nonempty (z := z) (S := S) (w := w) (h_stabilizer_3 i) (hunit w i))
      (fun u => w (z.val (D i u / u)))
  have all_in_set : ∀ i v, a i v ∈ Ξ i := fun i v => (ha i v).1
  have mem_xi : ∀ i w, b i w ∈ Ξ i := fun i w => (filter_unit_valued_membership.1 (hb i w).1).1
  refine ⟨fun i v => v (z.val (D i (a i v) / a i v)), fun i w => w (z.val (D i (b i w) / b i w)),
    fun i v => ?_, fun i w => ?_, fun i => ?_, fun i v u hu => ?_, fun i w u hu hadm => ?_,
    fun i v => ⟨a i v, all_in_set i v, rfl⟩, ?_⟩
  · exact (AbsoluteValue.pos_iff _).2 (house_zero_eq_zero_house_function_and_theta_polynomials i _ (all_in_set i v))
  · exact (AbsoluteValue.pos_iff _).2 (house_zero_eq_zero_house_function_and_theta_polynomials i _ (mem_xi i w))
  · refine ((Ξ i).finite_toSet.biUnion fun u hu =>
      FinitePlace.hasFiniteMulSupport (house_zero_eq_zero_house_function_and_theta_polynomials i u hu)).subset fun w hw => ?_
    exact Set.mem_biUnion (mem_xi i w) hw
  · exact (Finset.le_sup' (fun u => v (z.val (D i u / u))) hu).trans_eq (ha i v).2
  · exact (Finset.le_sup' (fun u => w (z.val (D i u / u))) (filter_unit_valued_membership.2 ⟨hu, hadm⟩)).trans_eq (hb i w).2
  · exact h_j_bound_2 a b all_in_set mem_xi fun w hS i => (filter_unit_valued_membership.1 (hb i w).1).2 hS

end bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2
