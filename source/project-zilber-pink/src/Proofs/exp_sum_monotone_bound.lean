module

public import Proofs.flat_instance_sigma_decomposition
import Proofs.slice_fiber_entropy_decomposition

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
open flat_instance_indexed_norm_entropy_fiber slice_fiber_entropy_decomposition
open Flat (eval_subst_valuation)

theorem exp_sum_monotone_in_denominator {ι : Type} [Fintype ι] {γ : ι → ℝ} {Γ g G : ℝ} (hG : 0 < G)
    (h : G ≤ g) (hs : ∑ i, Real.exp (γ i / g) ≤ Real.exp (Γ / g)) :
    ∑ i, Real.exp (γ i / G) ≤ Real.exp (Γ / G) := by
  have hg : 0 < g := hG.trans_le h
  have hd : 0 ≤ 1 / G - 1 / g := sub_nonneg.2 (one_div_le_one_div_of_le hG h)
  have hγ (i : ι) : γ i ≤ Γ := (div_le_div_iff_of_pos_right hg).1 <| Real.exp_le_exp.1 <|
    (single_le_sum (fun j _ => (Real.exp_pos (γ j / g)).le) (mem_univ i)).trans hs
  calc ∑ i, Real.exp (γ i / G) = ∑ i, Real.exp (γ i / g) * Real.exp (γ i * (1 / G - 1 / g)) :=
        sum_congr rfl fun i _ => by rw [← Real.exp_add]; ring_nf
    _ ≤ (∑ i, Real.exp (γ i / g)) * Real.exp (Γ * (1 / G - 1 / g)) := by
        rw [sum_mul]; gcongr with i; exact hγ i
    _ ≤ Real.exp (Γ / G) := by
        grw [hs]; rw [← Real.exp_add]; ring_nf; rfl

theorem exp_sum_bound_on_flat (F : Flat) (a : flat_instance_indexed_norm_entropy_fiber) {M ι : Type} [DecidableEq M] [Fintype ι]
    (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {v₀ : a.V} (h₀ : v₀ ∈ S)
    {G : ℝ} (hG : 0 < G) (h : G ≤ eval_subst_valuation fun v : S => a.y v) (e : ι → M)
    (hT : ∀ i, (fun x => if c v₀ (x v₀) = e i then a.T x else 0) ≠ 0)
    (he : Function.Injective e) :
    ∑ i, Real.exp ((a.flat_set_T fun x => if c v₀ (x v₀) = e i then a.T x else 0).int_to_real_add_hom F / G) ≤
      Real.exp (a.int_to_real_add_hom F / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [univ_eq_empty, sum_empty]; positivity
  have hg : 0 < F.g fun v : S => a.y v := by rw [flat_mean_sup_projection_equals_g]; exact hG.trans_le h
  have key := slice_fiber_entropy_decomposition.entropy_log_sum_inequality (S := S) (m₀ := i₀) F.tovaluation_class_entropy_decomposition_determinant_3 a.y hT hg
    (fun v z => a.wt v z.1)
  have hp := (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 a.y).phi_monotone_under_factorization (T := a.T) (nonzero_slice_fiber_entropy_decomposition (m₀ := i₀) ⟨v₀, h₀⟩
      (T := fun i x => if c v₀ (x v₀) = e i then a.T x else 0) (hT i₀))
    (fun v z => if v ∈ S then c v z.1 = e z.2 else z.2 = i₀) (fun _ => Prod.fst) ?_ ?_ a.wt
  · have hs := (Real.log_le_iff_le_exp (sum_pos (fun i _ => Real.exp_pos _) ⟨i₀, mem_univ _⟩)).1
      ((le_div_iff₀ hg).2 (by linarith [key.trans hp]))
    have := exp_sum_monotone_in_denominator hG (by rwa [flat_mean_sup_projection_equals_g]) hs
    simp only [int_to_real_add_hom, flat_set_T, add_div, Real.exp_add, ← sum_mul]
    gcongr; exact this
  · intro z hz
    rw [case_split_slice_fiber_entropy_decomposition h₀]
    by_cases hx : a.T (fun v => (z v).1) = 0
    · simp [hx]
    have boolean_component_weight (u) (hu : u ∈ S) : c u (z u).1 = e (z u).2 := by simpa [hu] using hz u
    rw [ite_eq_left ⟨fun u hu => he ((boolean_component_weight u hu).symm.trans ((hc _ hx u hu v₀ h₀).trans (boolean_component_weight v₀ h₀))),
      fun u hu => by simpa [hu] using hz u⟩]
    simp [boolean_component_weight v₀ h₀]
  · intro z hz v
    rw [case_split_slice_fiber_entropy_decomposition h₀] at hz
    split_ifs at hz with h_cons_le_sum cons_le_sum_pairs <;> try exact absurd rfl hz
    split_ifs with h_mem_set_3
    · rw [h_cons_le_sum.1 v h_mem_set_3, ← cons_le_sum_pairs]; exact hc _ hz v h_mem_set_3 v₀ h₀
    · exact h_cons_le_sum.2 v h_mem_set_3

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
