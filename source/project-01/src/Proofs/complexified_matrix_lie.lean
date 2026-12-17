import Proofs.irreducible_component_dimension_2
import Proofs.irreducible_component_dimension

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Sub (r : ℕ) := Submodule ℚ (Matrix (Fin r) (Fin r) ℚ)
def moment_matrix (T : valuation_ring_structure (g + r)) : valuation_ring_structure g := T.submatrix (Fin.castAdd r) (Fin.castAdd r)
def submatrix_top_left_sum_type {R : Type} (A : real_matrix (g + r) R) : real_matrix g R :=
  A.submatrix (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r))
def main_result_6_2 (T : valuation_ring_structure (g + r)) : real_matrix (g + r) ℂ := fromCols (extract_row_from_torus T) (Matrix.of fun a =>
  Fin.addCases (fun i => star (extract_row_from_torus T a (Fin.castAdd r i))) fun j => low ℂ g j a)
def subring_of_pairs (T : valuation_ring_structure (g + r)) : real_matrix (g + r) ℂ := main_result_6_2 T * fromBlocks (I • 1) 0 0 (-I • 1) * (main_result_6_2 T)⁻¹
def toC {G : ℕ} (A : real_matrix G ℚ) : real_matrix G ℂ := A.map (Rat.cast : ℚ → ℂ)
def cons_bit {G : ℕ} (𝔩 : Lie G) : Submodule ℂ (real_matrix G ℂ) := Submodule.span ℂ (toC '' (𝔩 : Set (real_matrix G ℚ)))
def is_block_upper_triangular (A : real_matrix (g + r) ℚ) : Prop := subring_second_projection_condition A ∧ ∃ c : ℚ, ∀ j, A *ᵥ low ℚ g j = c • low ℚ g j
def compatible_tau_lie (𝔩 : Lie (g + r)) (T : valuation_ring_structure (g + r)) : Prop :=
  T ∈ extended_siegel_domain g r ∧ (∀ A ∈ 𝔩, is_block_upper_triangular A) ∧ ∀ A ∈ 𝔩, subring_of_pairs T * toC A - toC A * subring_of_pairs T ∈ cons_bit 𝔩
def good_sequence_properties (𝔥 : Lie (g + r)) (T : valuation_ring_structure (g + r)) : Prop := T ∈ extended_siegel_domain g r ∧ (∀ A ∈ 𝔥, is_block_upper_triangular A) ∧ subring_of_pairs T ∈ cons_bit 𝔥
def shifted_set (𝔩 : Lie (g + r)) (T₀ : valuation_ring_structure (g + r)) : Set (valuation_ring_structure (g + r)) := {T ∈ extended_siegel_domain g r | subring_of_pairs T - subring_of_pairs T₀ ∈ cons_bit 𝔩}
def ex_mem_degree_sum {G : ℕ} (𝔩 : Lie G) (T : valuation_ring_structure G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => tau_matrix T * toC A * extract_row_from_torus T) '' (𝔩 : Set (real_matrix G ℚ))))
def minimal_sub_object (T : valuation_ring_structure (g + r)) : Lie (g + r) := sInf {𝔥 | subring_of_pairs T ∈ cons_bit 𝔥}
def unit_is_type_fn (g : ℕ) (𝔲 : Sub r) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _
  {A | ∃ S ∈ 𝔲, A = fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0}
def combined_lie_algebra (𝔲 : Sub r) (T : valuation_ring_structure (g + r)) : Lie (g + r) := minimal_sub_object T ⊔ unit_is_type_fn g 𝔲
def index_type_constructor (𝔥 : Lie (g + r)) : Set (real_matrix (g + r) ℚ) :=
  {A ∈ 𝔥 | submatrix_top_left_sum_type A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = submatrix_top_left_sum_type (A * B - B * A)}}
def poly_bound_inductive (𝔥 : Lie (g + r)) (N : ℕ) : Prop := ∃ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ ∧ 𝔥.toSubmodule ≤ Submodule.span ℚ
  {A ∈ 𝔥 | ∃ B : real_matrix (g + r) ℤ, (∀ i j, |B i j| ≤ N) ∧ int_to_rat_matrix B = int_to_rat_matrix γ.1 * A * int_to_rat_matrix γ⁻¹.1}

def main_result (T : valuation_ring_structure (g + r)) (y : fin_g_coproduct (g + r) → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin (g + r) → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin (g + r) → ℂ := fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + a j
    let b : Fin (g + r) → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
abbrev discrete_parameter_type (g r M : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2} × extended_index_type_sieve_bilinear_intersection_axioms g M
def co (M : ℕ) (T : valuation_ring_structure (g + r)) (k : discrete_parameter_type g r M) : ℂ := main_result T (Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j =>
    k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0))
def main_result_5_2 (g r M : ℕ) : Subgroup (multiplicative_submultiplicative (g + r)) :=
  Subgroup.closure {γ | fixes_low_vectors γ ∧ ∀ T ∈ extended_siegel_domain g r, sieve_parameter_conditions (co M T) (co M (H_det_one γ.1 T))}
def product_powers {κ κ' : Type} (α : κ' → κ →₀ ℕ) (x : κ → ℂ) (i : κ') : ℂ := (α i).prod fun k e => x k ^ e
def to_int_finsupp (o : Option {p : Fin r × Fin r // p.1 ≤ p.2}) (j : Fin r) : ℚ :=
  o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def equivalent_quadratic_forms {M : ℕ} (𝔲 : Sub r) (β β' : discrete_parameter_type g r M →₀ ℕ) : Prop := β.degree = β'.degree ∧ ∀ S ∈ 𝔲,
  (β.sum fun k e => (e : ℚ) * (to_int_finsupp k.1 ⬝ᵥ S *ᵥ to_int_finsupp k.1)) = β'.sum fun k e => (e : ℚ) * (to_int_finsupp k.1 ⬝ᵥ S *ᵥ to_int_finsupp k.1)
structure cell_lifting_data (g r M : ℕ) (𝔲 : Sub r) where
  n : ℕ
  α : Fin n → discrete_parameter_type g r M →₀ ℕ
  𝒯 : Finset (Finset (Fin n))
  symm : ∀ S ∈ 𝔲, S.IsSymm
  model : F.cone_data_transcendence_cone_existence (extended_siegel_domain g r) (fun T => product_powers α (co M T)) 𝒯
  sep : ∀ T ∈ extended_siegel_domain g r, ∀ T' ∈ extended_siegel_domain g r,
    sieve_parameter_conditions (product_powers α (co M T)) (product_powers α (co M T')) ↔ T' ∈ orbit_action (main_result_5_2 g r M) (shifted_set (unit_is_type_fn g 𝔲) T)
  perm : ∀ π : extended_index_type_sieve_bilinear_intersection_axioms g M ≃ extended_index_type_sieve_bilinear_intersection_axioms g M, ∀ i, ∃ i', α i' = (α i).mapDomain (Prod.map id π)
  hom : ∀ i i', equivalent_quadratic_forms 𝔲 (α i) (α i')
  gen : ∀ T ∈ extended_siegel_domain g r, ∀ s : Finset (discrete_parameter_type g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, equivalent_quadratic_forms 𝔲 β β') →
    ∃ (γ : discrete_parameter_type g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
      ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l)
namespace cell_lifting_data
variable {M : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲)
def θ (T : valuation_ring_structure (g + r)) : Fin D.n → ℂ := product_powers D.α (co M T)
abbrev G_composition := F.G_composition D.θ
def is_toric_image_set (_ : cell_lifting_data g r M 𝔲) (S : Set (valuation_ring_structure (g + r))) : Prop :=
  ∃ 𝔥 T, good_sequence_properties 𝔥 T ∧ unit_is_type_fn g 𝔲 ≤ 𝔥 ∧ S = orbit_action (main_result_5_2 g r M) (shifted_set 𝔥 T)
def card_product_bound_T (_ : cell_lifting_data g r M 𝔲) (T : valuation_ring_structure (g + r)) : Set (valuation_ring_structure (g + r)) := orbit_action (main_result_5_2 g r M) (shifted_set (combined_lie_algebra 𝔲 T) T)
def low_rank_decomposition_circuit_complexity_encoding_3 (_ : cell_lifting_data g r M 𝔲) (S : Set (valuation_ring_structure (g + r))) (N : ℕ) : Prop :=
  ∃ 𝔥 T, good_sequence_properties 𝔥 T ∧ poly_bound_inductive 𝔥 N ∧ S = orbit_action (main_result_5_2 g r M) (shifted_set 𝔥 T)
def implies_loc (K : Subfield ℂ) (T : valuation_ring_structure (g + r)) := F.implies_loc (extended_siegel_domain g r) D.θ K T
def specialized_dimension (T : valuation_ring_structure (g + r)) : ℕ := F.dim (extended_siegel_domain g r) D.G_composition (D.implies_loc F.algebraic_closure_Q_galois_stabilizer_arithmetic T)
def specialized_invariant_int (W : Set (valuation_ring_structure (g + r))) : ℤ := F.codimension_irreducible_component_dimension_3 (extended_siegel_domain g r) D.G_composition D.is_toric_image_set W
def level_relation (V : Set (valuation_ring_structure (g + r))) (T : valuation_ring_structure (g + r)) : Prop := F.level_relation (extended_siegel_domain g r) D.θ D.card_product_bound_T V T
def structure_good_function (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → valuation_ring_structure (g + r)) (q : valuation_ring_structure (g + r)) : Prop :=
  q ∈ extended_siegel_domain g r ∧ ∀ f ∈ F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
end cell_lifting_data
structure compatible_isomorphism_structure (σ : ℂ ≃+* ℂ) (T T' : valuation_ring_structure (g + r)) (u : ℕ → real_matrix (g + r) ℤ) : Prop where
  src : T ∈ extended_siegel_domain g r
  tgt : T' ∈ extended_siegel_domain g r
  pure : is_Galois_equivariant_pair σ (moment_matrix T) (moment_matrix T') fun N => submatrix_top_left_sum_type (u N)
  zmod_cast_compatibility : ∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (u N) (u N')
  row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    approx_mod_integer N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : fin_g_coproduct (g + r) → ℤ,
    σ (main_result T fun i => (y i : ℚ) / N) = κ * main_result T' fun i => ((u N' *ᵥ y) i : ℚ) / N
structure lie_algebra_extension_property (𝔮 𝔟 h_lie_subalgebra : Lie (g + r)) (𝔲 : Sub r) : Prop where
  le : 𝔟 ≤ 𝔮 ∧ 𝔮 ≤ 𝔟.normalizer ∧ h_lie_subalgebra ≤ 𝔮 ∧ unit_is_type_fn g 𝔲 ≤ h_lie_subalgebra ⊓ 𝔟
  ex : ∀ T, good_sequence_properties 𝔮 T → ∃ T' ∈ shifted_set 𝔟 T, good_sequence_properties h_lie_subalgebra T' ∧ ex_mem_degree_sum (h_lie_subalgebra ⊓ 𝔟) T' = Module.finrank ℚ 𝔲
def fin_sum_reindex_equiv (g₁ r₁ g r : ℕ) : Fin (g₁ + r₁) ⊕ Fin (g + r) ≃ Fin ((g₁ + g) + (r₁ + r)) :=
  ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)
def product_D_functional {g₁ r₁ : ℕ} (s : valuation_ring_structure (g₁ + r₁)) (T : valuation_ring_structure (g + r)) : valuation_ring_structure ((g₁ + g) + (r₁ + r)) :=
  reindex (fin_sum_reindex_equiv g₁ r₁ g r) (fin_sum_reindex_equiv g₁ r₁ g r) (fromBlocks s 0 0 T)
def analytic_matrix_path_property (T : ℂ → valuation_ring_structure (g + r)) : Prop := structure_differentiable_at_zero (zero_adjoined_range T) ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ extended_siegel_domain g r
def rank_one_support_property (g r M : ℕ) (𝔲 : Sub r) (V : Set (valuation_ring_structure (g + r))) : Prop := ∃ j₀ : Fin r,
  𝔲 = Submodule.span ℚ {single j₀ j₀ 1} ∧
    V ⊆ orbit_action (main_result_5_2 g r M) {T ∈ extended_siegel_domain g r | ∀ j ≠ j₀, ∀ a ≠ Fin.natAdd g j, T a (Fin.natAdd g j) = 0}
abbrev local_data_structure_local_embedding_approximation_2 := ∀ g r _M : ℕ, Sub r → Set (valuation_ring_structure (g + r)) → Prop
def holds_free_lattice_evaluation : local_data_structure_local_embedding_approximation_2 := fun _ _ _ _ _ => True
def set_indicator_representation (P : ∀ (g r M : ℕ) (𝔲 : Sub r), cell_lifting_data g r M 𝔲 → Prop) : Prop :=
  ∀ g, chain_threshold_structure fun M => ∀ r 𝔲 D, P g r M 𝔲 D

def symmetric_sub_algebra_nonempty : Prop := ∀ g, chain_threshold_structure fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (cell_lifting_data g r M 𝔲)
def approximation_extension_property_theta_series_lie_algebra : Prop := ∀ g r σ (T : valuation_ring_structure (g + r)) τ' u₀, T ∈ extended_siegel_domain g r → is_Galois_equivariant_pair σ (moment_matrix T) τ' u₀ → ∀ L, 0 < L →
  ∃ T' u, compatible_isomorphism_structure σ T T' u ∧ moment_matrix T' = τ' ∧ (∀ N, submatrix_top_left_sum_type (u N) = u₀ N) ∧
    ∀ j, u L *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1
def invariant_preservation_under_sigma : Prop := ∀ g r σ (T T' : valuation_ring_structure (g + r)) u (𝔲 : Sub r), compatible_isomorphism_structure σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
  ex_mem_degree_sum (combined_lie_algebra 𝔲 T') T' = ex_mem_degree_sum (combined_lie_algebra 𝔲 T) T ∧ permutation_agreement_data u (index_type_constructor (combined_lie_algebra 𝔲 T)) (index_type_constructor (combined_lie_algebra 𝔲 T'))
def spectral_dimension_formula : Prop := set_indicator_representation fun g r M 𝔲 D => F.Spec (extended_siegel_domain g r) D.θ D.is_toric_image_set D.card_product_bound_T D.low_rank_decomposition_circuit_complexity_encoding_3 (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, good_sequence_properties 𝔥 T → unit_is_type_fn g 𝔲 ≤ 𝔥 →
    F.dim (extended_siegel_domain g r) D.G_composition (orbit_action (main_result_5_2 g r M) (shifted_set 𝔥 T)) + Module.finrank ℚ 𝔲 = ex_mem_degree_sum 𝔥 T
def nonvanishing_lie_ideal_bound : Prop := ∀ g, chain_threshold_structure fun M => ∀ r (T : ℂ → valuation_ring_structure (g + r)) (c₀ : discrete_parameter_type g r M), analytic_matrix_path_property T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, compatible_tau_lie 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ shifted_set 𝔩 (T 0)) ∧
    ∀ a b, is_algebraically_dependent a (zero_adjoined_range T) → is_algebraically_dependent b (fun t => F.ratio_in_field (co M) c₀ (T t)) → ex_mem_degree_sum 𝔩 (T 0) + 1 ≤ a + b
def vanishing_on_subvariety : Prop := set_indicator_representation fun g r _ 𝔲 D => ∀ V (T : ℂ → valuation_ring_structure (g + r)), F.ring_like_structure_on_relation (extended_siegel_domain g r) D.G_composition V → analytic_matrix_path_property T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → is_algebraically_dependent 1 (zero_adjoined_range T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ shifted_set (unit_is_type_fn g 𝔲) (T 0)) → D.level_relation V (T 0)
def lie_algebra_decomposition_property_theta_series_lie_algebra : Prop := ∀ g, chain_threshold_structure fun M => ∀ r (W : Set (valuation_ring_structure (g + r))), F.is_irreducible_component_irreducible_component_dimension_3 (extended_siegel_domain g r) (F.G_composition (co M)) W →
  ∃ (B : Set (valuation_ring_structure (g + r))) (h : valuation_ring_structure (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.G_composition (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ orbit_action (main_result_5_2 g r M) B) ∧
    (∀ T ∈ B, compatible_tau_lie 𝔩 T ∧ B ⊆ shifted_set 𝔩 T ∧ ∀ coset_elem, B ⊆ shifted_set coset_elem T → 𝔩 ≤ coset_elem) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → multiplicative_submultiplicative (g + r)),
      (∀ i, γ i ∈ main_result_5_2 g r M ∧ ∀ T ∈ B, H_det_one (γ i).1 T ∈ B) ∧ ∀ Y, is_block_upper_triangular Y →
        A * Y - Y * A = ∑ i, c i • (int_to_rat_matrix (γ i).1 * Y * int_to_rat_matrix (γ i)⁻¹.1 - Y)
def cardinality_bound_from_separation : Prop := set_indicator_representation fun g r _ _ D => ∀ (g₁ r₁ : ℕ) V (ε : ℝ), F.ring_like_structure_on_relation (extended_siegel_domain g r) D.G_composition V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ extended_siegel_domain g₁ r₁, ∀ (k N : ℕ) (S : Finset (valuation_ring_structure (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (extended_siegel_domain g r) D.G_composition (D.card_product_bound_T p) = k ∧ ∃ 𝔥, good_sequence_properties 𝔥 (product_D_functional s p) ∧ poly_bound_inductive 𝔥 N ∧
      ∀ T ∈ extended_siegel_domain g r, good_sequence_properties 𝔥 (product_D_functional s T) → T ∈ D.card_product_bound_T p) →
    (∀ p ∈ S, ∀ q ∈ S, sieve_parameter_conditions (D.θ p) (D.θ q) → p = q) → C * (N : ℝ) ^ ε < S.card → ∃ p ∈ S, D.level_relation V p

def SL : Prop := ∀ g r (𝔮 𝔟 : Lie (g + r)) (𝔲 : Sub r) T, good_sequence_properties 𝔮 T → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → unit_is_type_fn g 𝔲 ≤ 𝔟 →
  ∃ h_lie_subalgebra theta_series_sub, 𝔲 ≤ theta_series_sub ∧ lie_algebra_extension_property 𝔮 𝔟 h_lie_subalgebra theta_series_sub ∧ ((∀ A ∈ 𝔮, ∀ B ∈ 𝔮, IsNilpotent A → IsNilpotent B → submatrix_top_left_sum_type A = 0 →
    submatrix_top_left_sum_type B = 0 → A * B - B * A ∈ unit_is_type_fn g 𝔲) → theta_series_sub = 𝔲)
def separation_implies_finiteness : Prop := set_indicator_representation fun g r M 𝔲 D => ∀ (𝔮 : Lie (g + r)) (𝒰 : Ultrafilter ℕ) (p : ℕ → valuation_ring_structure (g + r)) (z : ℕ),
  unit_is_type_fn g 𝔲 ≤ 𝔮 → 0 < z → (∀ m, good_sequence_properties 𝔮 (p m) ∧ D.specialized_dimension (p m) = z) → ∃ 𝔟 q, unit_is_type_fn g 𝔲 ≤ 𝔟 ∧ 𝔟 ≤ 𝔮 ∧
    good_sequence_properties (𝔮 ⊓ 𝔟.normalizer) q ∧ D.structure_good_function F.algebraic_closure_Q_galois_stabilizer_arithmetic 𝒰 p q ∧ Module.finrank ℚ 𝔲 < ex_mem_degree_sum 𝔟 q ∧
    ∀ h_lie_subalgebra theta_series_sub (D₁ : cell_lifting_data g r M theta_series_sub), lie_algebra_extension_property (𝔮 ⊓ 𝔟.normalizer) 𝔟 h_lie_subalgebra theta_series_sub → ∃ (a a' : ℕ → valuation_ring_structure (g + r)), ∃ q' ∈ shifted_set 𝔟 q,
      good_sequence_properties h_lie_subalgebra q' ∧ D₁.structure_good_function F.algebraic_closure_Q_galois_stabilizer_arithmetic 𝒰 a' q' ∧ ∀ᶠ m in (𝒰 : Filter ℕ), D.implies_loc F.algebraic_closure_Q_galois_stabilizer_arithmetic (a m) = D.implies_loc F.algebraic_closure_Q_galois_stabilizer_arithmetic (p m) ∧
        a' m ∈ shifted_set 𝔟 (a m) ∧ compatible_tau_lie 𝔟 (a m) ∧ good_sequence_properties h_lie_subalgebra (a' m) ∧ D₁.specialized_dimension (a' m) = 0 ∧
        ex_mem_degree_sum 𝔟 q + D₁.specialized_dimension q' + z ≤ ex_mem_degree_sum (𝔟 ⊓ combined_lie_algebra 𝔲 (a m)) (a m) + D.specialized_dimension q
def parametric_bounded_length (cls : local_data_structure_local_embedding_approximation_2) : Prop := set_indicator_representation fun g r M 𝔲 D => ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → valuation_ring_structure (g + r)) q,
  (∀ m, p m ∈ extended_siegel_domain g r) → D.structure_good_function F.algebraic_closure_Q_galois_stabilizer_arithmetic 𝒰 p q → cls g r M 𝔲 (D.implies_loc F.algebraic_closure_Q_galois_stabilizer_arithmetic q) →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.specialized_invariant_int (D.implies_loc F.algebraic_closure_Q_galois_stabilizer_arithmetic q) ≤ D.specialized_invariant_int (D.implies_loc F.algebraic_closure_Q_galois_stabilizer_arithmetic (p m))
def morphism_pair_property (cls : local_data_structure_local_embedding_approximation_2) : Prop := set_indicator_representation fun g r M 𝔲 D => ∀ V, F.is_irreducible_component_irreducible_component_dimension_3 (extended_siegel_domain g r) D.G_composition V → cls g r M 𝔲 V →
  {W | F.is_maximal_irreducible_in (extended_siegel_domain g r) D.G_composition D.is_toric_image_set V W}.Finite

def main_counting_statement (cls : local_data_structure_local_embedding_approximation_2) : Prop := set_indicator_representation fun g r M 𝔲 D => ∀ (E : Subfield ℂ) V, FiniteDimensional ℚ E →
  ex (1 / (2 * M ^ 2)) ∈ E → F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ E) V → cls g r M 𝔲 V → ∃ c k : ℕ,
    ∀ d, ∀ p ∈ V, F.bounded_degree_ultraproduct_valuation_measure E d (D.θ p) → ¬ D.level_relation V p → D.low_rank_decomposition_circuit_complexity_encoding_3 (D.card_product_bound_T p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : valuation_ring_structure (g + r)) (𝔫 : Lie (g + r)), (∀ y ∈ E, σ y = y) ∧ F.frobenius_data_unitary_approximation_setup (extended_siegel_domain g r) D.θ σ p p' ∧
        compatible_tau_lie 𝔫 p' ∧ unit_is_type_fn g 𝔲 ≤ 𝔫 ∧ shifted_set 𝔫 p' ⊆ shifted_set (combined_lie_algebra 𝔲 p') p' ∧ Module.finrank ℚ 𝔲 < ex_mem_degree_sum 𝔫 p' ∧ poly_bound_inductive 𝔫 c
def reduction_exists : Prop := (main_counting_statement rank_one_support_property → main_theorem_statement_theta_series_lie_algebra) ∧ (main_counting_statement holds_free_lattice_evaluation → main_congruent_subgroup_property ∧ main_theorem_statement_theta_series_lie_algebra)

theorem eq_f_theta_series_lie_algebra_2 {A : Type} : @theta_series_lie_algebra.ring_like_structure_on_relation A = @F.ring_like_structure_on_relation A := rfl
theorem eq_f_theta_series_lie_algebra_3 {A : Type} : @theta_series_lie_algebra.finite_witness_set A = @F.finite_witness_set A := rfl
theorem eq_f_theta_series_lie_algebra_4 {A : Type} : @theta_series_lie_algebra.finite_cover_exists_irreducible_component_dimension_3 A = @F.finite_cover_exists_irreducible_component_dimension_3 A := rfl
end theta_series_lie_algebra
