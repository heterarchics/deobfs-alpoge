module
public import Mathlib
public import Auxiliary.witt_vector_map_ev

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

def tree_node_tree_pullback_submodule {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (tree_node_tree_pullback_submodule dep) := Subtype.instDecidableEq

theorem bounded_index_finite {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (tree_node_tree_pullback_submodule dep) :=
  Finite.of_injective (fun v : tree_node_tree_pullback_submodule dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, boolean_component_weight⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by simpa using h
    subst this; rfl

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (tree_node_tree_pullback_submodule dep) := @Fintype.ofFinite _ (bounded_index_finite dep)

abbrev computable_with_exp_bound (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (tree_node_tree_pullback_submodule dep) K

abbrev grid_index_type {ι : Type} (dep : ι → ℕ) : Type := tree_node_tree_pullback_submodule dep →₀ ℕ

abbrev main_hypothesis_structure_valuation_geometric_conditions_2 (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def monomial_weight (v : tree_node_tree_pullback_submodule dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def dual_vector_sum_formula (ω : ι → ℝ) (a : grid_index_type dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * monomial_weight p v) a

def level_weight [DecidableEq ι] (a : grid_index_type dep) (l : ι) : ℕ := Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => if v.1.1 = l then p ^ v.1.2 else 0) a

section section_name_18
variable (K : Type) [CommRing K] (dep)

def weight_le_submodule_graded_ideal_witt_constructions_2 (ω : ι → ℝ) (γ : ℝ) : Submodule K (computable_with_exp_bound K dep) := restrictSupport K {a | dual_vector_sum_formula p ω a ≤ γ}
def weight_lt_submodule_graded_ideal_witt_constructions_2 (ω : ι → ℝ) (γ : ℝ) : Submodule K (computable_with_exp_bound K dep) := restrictSupport K {a | dual_vector_sum_formula p ω a < γ}
def weight_ge_submodule_graded_ideal_witt_constructions_2 (ω : ι → ℝ) (γ : ℝ) : Submodule K (computable_with_exp_bound K dep) := restrictSupport K {a | γ ≤ dual_vector_sum_formula p ω a}
def weight_gt_submodule (ω : ι → ℝ) (γ : ℝ) : Submodule K (computable_with_exp_bound K dep) := restrictSupport K {a | γ < dual_vector_sum_formula p ω a}
def weight_eq_submodule (ω : ι → ℝ) (γ : ℝ) : Submodule K (computable_with_exp_bound K dep) := restrictSupport K {a | dual_vector_sum_formula p ω a = γ}

abbrev filtration_submodule_graded_ideal_witt_constructions (T : ℝ) : Submodule K (computable_with_exp_bound K dep) := weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 T

abbrev filtration_dual (T : ℝ) : Type := Module.Dual K (filtration_submodule_graded_ideal_witt_constructions p dep K T)

def dual_annihilator_of_submodule (T : ℝ) (N : Submodule K (computable_with_exp_bound K dep)) : Submodule K (filtration_dual p dep K T) :=
  (N.comap (filtration_submodule_graded_ideal_witt_constructions p dep K T).subtype).dualAnnihilator
end section_name_18

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) : computable_with_exp_bound K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def main_hypothesis_structure_valuation_geometric_conditions_2.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S' :=
  fun l => WittVector.map f (z l)

variable (p dep) in
def teichm_ller_lift : main_hypothesis_structure_valuation_geometric_conditions_2 p ι (computable_with_exp_bound K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : tree_node_tree_pullback_submodule dep) else 0

variable (p dep) in
def frobenius_composition : computable_with_exp_bound K dep →ₐ[K] computable_with_exp_bound (computable_with_exp_bound K dep) dep :=
  ev K dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : computable_with_exp_bound K dep →+* computable_with_exp_bound (computable_with_exp_bound K dep) dep) (teichm_ller_lift p dep K) + teichm_ller_lift p dep (computable_with_exp_bound K dep))

variable (p) in
def D (I : grid_index_type dep) : Module.End K (computable_with_exp_bound K dep) :=
  ((lcoeff (computable_with_exp_bound K dep) I).restrictScalars K).comp (frobenius_composition p dep K).toLinearMap

variable (dep) in
def alg_ev_map (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) : computable_with_exp_bound K dep →ₐ[K] computable_with_exp_bound K dep :=
  ev K dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : K →+* computable_with_exp_bound K dep) y + teichm_ller_lift p dep K)

variable (dep) in
def comap_submodule_graded_ideal_witt_constructions (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (computable_with_exp_bound K dep) :=
  (weight_gt_submodule p dep K ω θ).comap (alg_ev_map dep K y).toLinearMap

variable (p) in
def int_to_witt_vector (y : ι → ℤ) : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K := fun l => (y l : WittVector p K)

def main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius {S : Type} [CommRing S] (i : ι → ℕ) (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps

def indicator_function_graded_ideal_witt_constructions [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0

def special_index_seq (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

def subtype_injection {n : ℕ} (v : Fin 6 × Fin n) : tree_node_tree_pullback_submodule (special_index_seq n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [special_index_seq, this]⟩

def subtype_base_element (n : ℕ) : tree_node_tree_pullback_submodule (special_index_seq n) := ⟨(6, 0), by simp [special_index_seq]⟩

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
