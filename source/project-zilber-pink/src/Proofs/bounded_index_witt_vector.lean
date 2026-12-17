module
public import Mathlib
public import Auxiliary.witt_vector_map_commutes

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

def tree_node_tree_pullback_submodule {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (tree_node_tree_pullback_submodule dep) := Subtype.instDecidableEq

theorem finite_coordinate_setoid_of_finite_index {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (tree_node_tree_pullback_submodule dep) :=
  ((Set.finite_iUnion fun l => (Set.finite_singleton l).prod (Set.finite_Iio (dep l))).subset
    (t := {v : ι × ℕ | v.2 < dep v.1}) fun v boolean_component_weight => Set.mem_iUnion.2 ⟨v.1, rfl, boolean_component_weight⟩).to_subtype

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (tree_node_tree_pullback_submodule dep) :=
  @Fintype.ofFinite _ (finite_coordinate_setoid_of_finite_index dep)

abbrev main_hypotheses_bundle_automorphic_transfer_framework_2 (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (tree_node_tree_pullback_submodule dep) K

abbrev spanning_communicator_condition {ι : Type} (dep : ι → ℕ) : Type := tree_node_tree_pullback_submodule dep →₀ ℕ

abbrev triplet_structure (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def dvd_map (v : tree_node_tree_pullback_submodule dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def degree_2 (ω : ι → ℝ) (a : spanning_communicator_condition dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * dvd_map p v) a

def iterated_power_tower_bounded_height_finiteness [DecidableEq ι] (a : spanning_communicator_condition dep) (l : ι) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => if v.1.1 = l then p ^ v.1.2 else 0) a

section section_name_82
variable (K : Type) [CommRing K] (dep)

def weight_le_submodule_graded_ideal_witt_constructions_2 (ω : ι → ℝ) (γ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := restrictSupport K {a | degree_2 p ω a ≤ γ}
def weight_lt_submodule_graded_ideal_witt_constructions_2 (ω : ι → ℝ) (γ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := restrictSupport K {a | degree_2 p ω a < γ}
def weight_ge_submodule_graded_ideal_witt_constructions_2 (ω : ι → ℝ) (γ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := restrictSupport K {a | γ ≤ degree_2 p ω a}
def weight_gt_submodule (ω : ι → ℝ) (γ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := restrictSupport K {a | γ < degree_2 p ω a}
def weight_eq_submodule (ω : ι → ℝ) (γ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := restrictSupport K {a | degree_2 p ω a = γ}

abbrev forall_D_t_T_o_m_x_R (T : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 T

abbrev filtration_dual (T : ℝ) : Type := Module.Dual K (forall_D_t_T_o_m_x_R p dep K T)

def dual_annihilator_of_submodule (T : ℝ) (N : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) : Submodule K (filtration_dual p dep K T) :=
  (N.comap (forall_D_t_T_o_m_x_R p dep K T).subtype).dualAnnihilator
end section_name_82

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : triplet_structure p ι S) : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def triplet_structure.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : triplet_structure p ι S) : triplet_structure p ι S' :=
  fun l => WittVector.map f (z l)

variable (p dep) in
def teichm_ller_lift : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : tree_node_tree_pullback_submodule dep) else 0

variable (p dep) in
def distance_bound_for_approximants_probabilistic_independence_bounds : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep :=
  ev K dep (triplet_structure.map (C : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep) (teichm_ller_lift p dep K) + teichm_ller_lift p dep (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep))

variable (p) in
def D (I : spanning_communicator_condition dep) : Module.End K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :=
  ((lcoeff (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) I).restrictScalars K).comp (distance_bound_for_approximants_probabilistic_independence_bounds p dep K).toLinearMap

variable (dep) in
def transpose_2 (y : triplet_structure p ι K) : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K dep :=
  ev K dep (triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) y + teichm_ller_lift p dep K)

variable (dep) in
def comap_submodule_graded_ideal_witt_constructions (y : triplet_structure p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :=
  (weight_gt_submodule p dep K ω θ).comap (transpose_2 dep K y).toLinearMap

variable (p) in
def int_to_witt_vector (y : ι → ℤ) : triplet_structure p ι K := fun l => (y l : WittVector p K)

def triplet_structure.main_conclusion_under_induction {S : Type} [CommRing S] (i : ι → ℕ) (z : triplet_structure p ι S) : triplet_structure p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps

def coefficients_small_mod_p [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0

def special_index_seq (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

def subtype_injection {n : ℕ} (v : Fin 6 × Fin n) : tree_node_tree_pullback_submodule (special_index_seq n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [special_index_seq, this]⟩

def subtype_base_element (n : ℕ) : tree_node_tree_pullback_submodule (special_index_seq n) := ⟨(6, 0), by simp [special_index_seq]⟩

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
