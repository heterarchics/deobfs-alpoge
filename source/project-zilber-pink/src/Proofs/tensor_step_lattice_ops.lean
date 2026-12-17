module

public import Proofs.step_measure_moments
public import Proofs.step_convolution_finite
public import Proofs.submodular_greedy_bound

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
variable {L : Type*} [valued_complete_lattice L]

theorem step_integral_representation_step_convolution_cross_integrals_3 {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L}
    (h0 : deg (F ∅) = 0) (top : F Finset.univ = ⊤) {z : step_function_structure_entropy_decomposition_determinant L} {f : ι → ℝ}
    (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    degree_integral_orthogonal_pair_lattice_steps deg z = ∫ a, layer_cake_function (fun D => deg (F D)) f a := by
  have e : ∀ a, layer_cake_function (fun D => deg (F D)) f a = deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 :=
    fun a => by simp only [layer_cake_function, step, top]
  rw [step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps]
  exact (split_integral_with_threshold ((integrable_mobius_function h0 f).congr
    (ae_of_all _ e))).trans (integral_congr_ae (ae_of_all _ fun a => (e a).symm))

section Parameters
variable {x y : step_function_structure_entropy_decomposition_determinant L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def tensor_step_sup (x y : step_function_structure_entropy_decomposition_determinant L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem tensor_step_le_sup {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)}
    (hp : p ∈ D) : x.step (β p.1) ⊓ y.step (γ p.2) ≤ tensor_step_sup x y β γ D :=
  Finset.le_sup (f := fun p => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem tensor_step_union (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    tensor_step_sup x y β γ (D ∪ E) = tensor_step_sup x y β γ D ⊔ tensor_step_sup x y β γ E :=
  Finset.sup_union

theorem tensor_step_intersection (hx : iterative_sequence_structure x β) (hy : iterative_sequence_structure y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1))))
    (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    tensor_step_sup x y β γ (D ∩ E) = tensor_step_sup x y β γ D ⊓ tensor_step_sup x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left)
    (Finset.sup_mono Finset.inter_subset_right)) ((modular_lattice_sup_inf_identity (x.anti.comp_monotone
    hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).le.trans
    (Finset.sup_le fun q hq => ?_))
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
  exact tensor_step_le_sup (p := q.1 ⊔ q.2) (Finset.mem_inter.2 ⟨hD le_sup_left h1, hE le_sup_right h2⟩)

theorem tensor_step_universal_is_top (hx : iterative_sequence_structure x β) (hy : iterative_sequence_structure y γ) : tensor_step_sup x y β γ Finset.univ = ⊤ :=
  eq_top_iff.2 <| Finset.le_sup_of_le (Finset.mem_univ (0, 0)) (by simp [hx.top, hy.top])

theorem x_step_as_tensor_step (hx : iterative_sequence_structure x β) (hy : iterative_sequence_structure y γ) (a : ℝ) :
    x.step a = tensor_step_sup x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (by simpa using hp)))
  rcases hx.next a with h | ⟨i, hi, h⟩
  · simp [h]
  · rw [h]
    exact Finset.le_sup_of_le (b := (i, 0)) (by simpa using hi) (by simp [hy.top])

theorem y_step_as_tensor_step (hx : iterative_sequence_structure x β) (hy : iterative_sequence_structure y γ) (a : ℝ) :
    y.step a = tensor_step_sup x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (by simpa using hp)))
  rcases hy.next a with h | ⟨j, hj, h⟩
  · simp [h]
  · rw [h]
    exact Finset.le_sup_of_le (b := (0, j)) (by simpa using hj) (by simp [hx.top])

theorem convolution_step_as_tensor_step (fin : (range x.step).Finite) (hx : iterative_sequence_structure x β) (hy : iterative_sequence_structure y γ) (c : ℝ) :
    (height_sum_le_bounded_arithmetic_instances_3 x y).step c = tensor_step_sup x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [convolution_step_formula_step_convolution_cross_integrals_3 fin, hx.convolution_finite]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with h | ⟨j, hj, h⟩
    · simp [h]
    · rw [h]
      exact tensor_step_le_sup (p := (i, j)) (by simp; linarith)
  · exact Finset.le_sup_of_le (Finset.mem_univ p.1)
      (inf_le_inf_left _ (y.anti (by simp at hp; linarith)))

theorem tensor_step_in_sublattice {S : Sublattice L} (hx : iterative_sequence_structure x β) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (D : Finset (Fin (n + 1) × Fin (m + 1))) : tensor_step_sup x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.bot_2
  exact Finset.sup_mem (S : Set L) (ha ▸ hxS a) (fun _ h _ h' => S.sup_mem h h') D _
    fun p _ => S.inf_mem (hxS _) (hyS _)
end Parameters

theorem deg_sublattice_subadditivity (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : step_function_structure_entropy_decomposition_determinant L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : degree_integral_orthogonal_pair_lattice_steps deg x + degree_integral_orthogonal_pair_lattice_steps deg y ≤ degree_integral_orthogonal_pair_lattice_steps deg (height_sum_le_bounded_arithmetic_instances_3 x y) := by
  obtain ⟨n, β, hβ⟩ := nonempty_lift_structure hx
  obtain ⟨m, γ, hγ⟩ := nonempty_lift_structure hy
  have e0 : deg (tensor_step_sup x y β γ ∅) = 0 := by simpa [tensor_step_sup] using h0
  have top := tensor_step_universal_is_top hβ hγ
  rw [step_integral_representation_step_convolution_cross_integrals_3 e0 top (x_step_as_tensor_step hβ hγ), step_integral_representation_step_convolution_cross_integrals_3 e0 top (y_step_as_tensor_step hβ hγ),
    step_integral_representation_step_convolution_cross_integrals_3 e0 top (convolution_step_as_tensor_step hx hβ hγ)]
  refine submodular_integral_superadditivity e0 (fun D E hD hE => ?_)
    (hβ.strict.monotone.comp monotone_fst) (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [tensor_step_union, tensor_step_intersection hβ hγ hD hE]
    exact sup _ (tensor_step_in_sublattice hβ hxS hyS D) _ (tensor_step_in_sublattice hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h1) (hγ.strict.monotone h2)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h1) (hγ.strict h2)

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
