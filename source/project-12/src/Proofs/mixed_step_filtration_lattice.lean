module

public import Proofs.lattice_step_measures
public import Proofs.step_convolution_decomposition
public import Proofs.greedy_marginal_layer_cake

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
variable {L : Type*} [valued_complete_lattice L]

theorem degree_integral_formula_step_convolution_cross_integrals {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L} (h0 : deg (F ∅) = 0)
    (top : F Finset.univ = ⊤) {z : step_function_structure_entropy_decomposition_determinant L} {f : ι → ℝ} (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    degree_integral_orthogonal_pair_lattice_steps deg z = ∫ a, layer_cake_function (fun D => deg (F D)) f a := by
  have e : layer_cake_function (fun D => deg (F D)) f = fun a => deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 := by
    funext a
    rw [layer_cake_function, step, top]
  have int := integrable_mobius_function (g := fun D => deg (F D)) h0 f
  rw [e] at int ⊢
  exact integral_split_at_zero int

section data_structure_valuation_approximation_graph
variable {x y : step_function_structure_entropy_decomposition_determinant L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def canonical_chain (x y : step_function_structure_entropy_decomposition_determinant L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ) (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem mixed_step_le_each_term {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)} (hp : p ∈ D) :
    x.step (β p.1) ⊓ y.step (γ p.2) ≤ canonical_chain x y β γ D :=
  Finset.le_sup (f := fun p : Fin (n + 1) × Fin (m + 1) => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem mixed_step_union_eq_sup (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    canonical_chain x y β γ (D ∪ E) = canonical_chain x y β γ D ⊔ canonical_chain x y β γ E := Finset.sup_union

theorem mixed_step_inter_eq_inf_upper_set (hx : step_finite_decomposition x β) (hy : step_finite_decomposition y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1)))) (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    canonical_chain x y β γ (D ∩ E) = canonical_chain x y β γ D ⊓ canonical_chain x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
    ((antitone_sup_inf_product_identity (x.anti.comp_monotone hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).trans_le
      (Finset.sup_le fun q hq => mixed_step_le_each_term (p := q.1 ⊔ q.2) ?_))
  exact Finset.mem_inter.2 ⟨hD le_sup_left (Finset.mem_product.1 hq).1, hE le_sup_right (Finset.mem_product.1 hq).2⟩

theorem mixed_step_univ_eq_top (hx : step_finite_decomposition x β) (hy : step_finite_decomposition y γ) : canonical_chain x y β γ Finset.univ = ⊤ :=
  top_le_iff.1 (by simpa [hx.top, hy.top] using mixed_step_le_each_term (x := x) (y := y) (β := β) (γ := γ) (Finset.mem_univ (0, 0)))

theorem mixed_step_recovers_x_step (hx : step_finite_decomposition x β) (hy : step_finite_decomposition y γ) (a : ℝ) :
    x.step a = canonical_chain x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (Finset.mem_filter.1 hp).2))
  rcases hx.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hy.top]) (mixed_step_le_each_term (p := (i, 0)) (by simpa using hi))

theorem mixed_step_recovers_y_step (hx : step_finite_decomposition x β) (hy : step_finite_decomposition y γ) (a : ℝ) :
    y.step a = canonical_chain x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (Finset.mem_filter.1 hp).2))
  rcases hy.next a with e | ⟨j, hj, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hx.top]) (mixed_step_le_each_term (p := (0, j)) (by simpa using hj))

theorem sum_step_mixed_step_formula (fin : (range x.step).Finite) (hx : step_finite_decomposition x β) (hy : step_finite_decomposition y γ) (c : ℝ) :
    (derivation_finite_sum_bound x y).step c = canonical_chain x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [convolution_step_formula_step_convolution_cross_integrals_2 fin, hx.step_convolution_finite_reduction]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ mixed_step_le_each_term (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ p.1))

theorem mixed_step_in_sublattice {S : Sublattice L} (hx : step_finite_decomposition x β) (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : canonical_chain x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.app_bot
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)
end data_structure_valuation_approximation_graph

theorem degree_subadditivity_sum (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : step_function_structure_entropy_decomposition_determinant L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : degree_integral_orthogonal_pair_lattice_steps deg x + degree_integral_orthogonal_pair_lattice_steps deg y ≤ degree_integral_orthogonal_pair_lattice_steps deg (derivation_finite_sum_bound x y) := by
  obtain ⟨n, β, hβ⟩ := sorted_enumeration_exists hx
  obtain ⟨m, γ, hγ⟩ := sorted_enumeration_exists hy
  have bot : deg (canonical_chain x y β γ ∅) = 0 := h0
  rw [degree_integral_formula_step_convolution_cross_integrals bot (mixed_step_univ_eq_top hβ hγ) (mixed_step_recovers_x_step hβ hγ), degree_integral_formula_step_convolution_cross_integrals bot (mixed_step_univ_eq_top hβ hγ) (mixed_step_recovers_y_step hβ hγ),
    degree_integral_formula_step_convolution_cross_integrals bot (mixed_step_univ_eq_top hβ hγ) (sum_step_mixed_step_formula hx hβ hγ)]
  refine subadditive_mobius_integral bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [mixed_step_union_eq_sup, mixed_step_inter_eq_inf_upper_set hβ hγ hD hE]
    exact sup _ (mixed_step_in_sublattice hβ hxS hyS D) _ (mixed_step_in_sublattice hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
