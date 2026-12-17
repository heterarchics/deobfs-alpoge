import Proofs.witt_vector_filtration_13
import Proofs.witt_coefficient_filter_bound

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

namespace phase_map_structure_matrix_quadratic_forms_2

variable {K S σ : Type} [Field K] [CommRing S] [Algebra K S]

private def valuation_ideal_filter (Φ : ℤ → Submodule K S) (ω : σ → ℤ) (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ S) where
  F d :=
    { carrier := {f | ∀ I, f.coeff I ∈ Φ (Finsupp.weight ω I + d)}
      add_mem' := fun {a b} ha hb I => by
        have e : (a + b).coeff I = a.coeff I + b.coeff I := by simp
        rw [e]
        exact add_mem (ha I) (hb I)
      zero_mem' := fun I => by simp
      neg_mem' := fun ha I => by rw [coeff_neg]; exact neg_mem (ha I) }
  one I := by
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h
      simpa using h1
    · exact zero_mem _
  mul {x y a b} ha hb I := by
    classical
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    have hq' : q.1 + q.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have h := hmul _ _ (Submodule.mul_mem_mul (ha q.1) (hb q.2))
    rw [← hq', map_add]
    convert h using 2
    ring

private theorem filtered_submodule_mem_iff_witt_filtered_submodule {Φ : ℤ → Submodule K S} {ω : σ → ℤ} {h1 : (1 : S) ∈ Φ 0}
    {hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)} {d : ℤ} {f : MvPolynomial σ S} :
    f ∈ (valuation_ideal_filter Φ ω h1 hmul).F d ↔ ∀ I, f.coeff I ∈ Φ (Finsupp.weight ω I + d) :=
  Iff.rfl

private theorem filtered_submodule_monotone_witt_filtered_submodule {Φ : ℤ → Submodule K S} (hΦ : Monotone Φ) (ω : σ → ℤ)
    (h1 : (1 : S) ∈ Φ 0) (hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)) :
    Monotone (valuation_ideal_filter Φ ω h1 hmul).F := fun d e hde f hf I =>
  hΦ (by linarith) (filtered_submodule_mem_iff_witt_filtered_submodule.mp hf I)

private theorem filtered_submodule_prod_mem {R ι : Type} [CommRing R] (Ψ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant R) (t : Finset ι) (f : ι → R)
    (d : ι → ℤ) (h : ∀ i ∈ t, f i ∈ Ψ.F (d i)) : ∏ i ∈ t, f i ∈ Ψ.F (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem witt_vector_filtration_coeff_iff {p : ℕ} {Φ : ℤ → Submodule K S} {ω : σ → ℤ} {h1 : (1 : S) ∈ Φ 0}
    {hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)} {m : ℕ} {γ : ℤ} {a : WittVector p (MvPolynomial σ S)} :
    bounded_height_framework_2.height_bound_implications.bounded_pole_structure.witt_coefficient_filter_condition p (valuation_ideal_filter Φ ω h1 hmul) 2 (-γ) m a ↔
      ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j)) := by
  refine forall₂_congr fun j _ => ?_
  rw [filtered_submodule_mem_iff_witt_filtered_submodule]
  refine forall_congr' fun I => ?_
  rw [show Finsupp.weight ω I + (-γ + ((2 : ℕ) : ℤ) * j) * (p : ℤ) ^ j
      = Finsupp.weight ω I - p ^ j * (γ - 2 * j) by push_cast; ring]

end phase_map_structure_matrix_quadratic_forms_2

open phase_map_structure_matrix_quadratic_forms_2 in
theorem extended_substitution_polynomial : phase_map_structure_matrix_quadratic_forms_2 := by
  intro p _ m K S κ _ _ _ _ Φ ω hΦ h1 hmul N
  rcases subsingleton_or_nontrivial S with hS | hS
  · have cubic_diophantine_bound_for_helper_fn : ∀ (x : S) d, x ∈ Φ d := fun x d => by
      rw [Subsingleton.elim x 0]
      exact zero_mem _
    exact ⟨fun _ _ _ _ _ => ⟨fun _ _ _ => cubic_diophantine_bound_for_helper_fn _ _, fun _ _ _ => cubic_diophantine_bound_for_helper_fn _ _⟩,
      fun _ _ _ _ _ _ => fun _ _ _ => cubic_diophantine_bound_for_helper_fn _ _, fun _ _ _ _ _ _ => cubic_diophantine_bound_for_helper_fn _ _⟩
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set weighted_degree_bound := valuation_ideal_filter Φ ω h1 hmul
  obtain ⟨Ψ, -, hΨ⟩ := (bounded_height_framework_2.height_bound_implications.bounded_pole_structure.witt_main_result p (computable_with_exp_bound S fun _ : κ => m + 1) weighted_degree_bound 2 m
    (filtered_submodule_monotone_witt_filtered_submodule hΦ ω h1 hmul)).1
  have hN : ∀ γ a, N γ a ↔ a ∈ Ψ.F (-γ) := fun γ a => by
    rw [hΨ, witt_vector_filtration_coeff_iff]
  refine ⟨fun γ a b ha hb => ⟨?_, ?_⟩, fun γ γ' a b ha hb => ?_, fun ι γ η hη I' I => ?_⟩
  · rw [hN] at ha hb ⊢
    exact add_mem ha hb
  · rw [hN] at ha ⊢
    exact neg_mem ha
  · rw [hN] at ha hb ⊢
    rw [neg_add]
    exact Ψ.mul ha hb
  · have hmem : ∀ v ∈ I'.support, ((η v.1.1).coeff v.1.2) ^ I' v ∈
        weighted_degree_bound.F (I' v * -((p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2))) := by
      intro v _
      refine weighted_degree_bound.pow ?_ _
      rw [filtered_submodule_mem_iff_witt_filtered_submodule]
      intro J
      have := hη v.1.1 v.1.2 (Nat.lt_succ_iff.mp v.2) J
      convert this using 2
      ring
    have h := filtered_submodule_mem_iff_witt_filtered_submodule.mp (filtered_submodule_prod_mem weighted_degree_bound I'.support _ _ hmem) I
    have e : ev K (fun _ : ι => m + 1) η (monomial I' (1 : K))
        = ∏ v ∈ I'.support, ((η v.1.1).coeff v.1.2) ^ I' v := by
      simp [ev, aeval_monomial, Finsupp.prod]
    rw [e]
    convert h using 2
    rw [sub_eq_add_neg]
    congr 1
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nsmul_eq_mul]
    ring

end bounded_height_framework_2.witt_vector_valuation_filtration
