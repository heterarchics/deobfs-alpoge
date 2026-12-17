import Proofs.height_chain_counting
import Proofs.prime_pullback_transcendence
import Proofs.germ_hyperfilter_foundation
import Proofs.separating_spanning_polynomials
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open reduction_valuation_roth (weighted_sum_sieve_parameters_and_approximation ultrafilter_limit_structure_reduction_valuation_roth)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield reducible_to_good_system valuation_span_membership existence_of_Hodge_point)
noncomputable section

structure enriched_data (δ n : ℕ) : Type 1 where
  K : Type
  [subfield_gen : Field K]
  [reduction_map_nonvanishing_coefficient : NumberField K]
  f : rigid_polynomial_system K δ
  σ : K →+* dual_algebraic_closure_Q
  (D J : ℕ)
  C : tower_data_height_chain_conjectures f σ n D (n * (finrank ℚ K * D) ^ n) (3 * J)
  g : GL (Fin 3) dual_algebraic_closure_Q
  (U τ : ℝ)
  sigma_tendsto_at_top : n * D ^ n ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : Flat f σ g U
  low : ∀ j ≤ 3 * J, main_arithmetic_geometry_results τ (C.X j)
  option_condition : ¬ ∃ g', Flat f σ g' (n * (D : ℝ) ^ n * (τ + U / (δ : ℝ) ^ J))
attribute [instance] enriched_data.subfield_gen enriched_data.reduction_map_nonvanishing_coefficient
structure ultrafilter_limit_homomorphism (δ : ℕ) : Type 1 where
  two : 2 ≤ δ
  d : ∀ n, enriched_data δ n
  j₀ : ℕ → ℕ
  shift_join : ∀ i, ∀ᶠ n in germ_filter, i ≤ j₀ n ∧ j₀ n + i ≤ 2 * (d n).J ∧ (d n).C.m (j₀ n + i) ≤ δ * (d n).C.m (j₀ n)

abbrev successor_via : ultrafilter_limit_structure_reduction_valuation_roth := ⟨ℕ, hyperfilter ℕ, fun n => n,
  tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)⟩
abbrev Q : Type := successor_via.Q
instance : Algebra dual_algebraic_closure_Q Q := (fun σ : ultrafilter_limit_structure_reduction_valuation_roth => (inferInstance : Algebra dual_algebraic_closure_Q σ.Q)) successor_via
def bounded_value_group_property (D : ℕ → ℕ) (w : ℕ → ℝ) (a : Q) : Prop := ∃ c : ℕ, ∀ᶠ n in germ_filter, weighted_sum_sieve_parameters_and_approximation ![1, germ_rep a n] ≤ c * (D n : ℝ) ^ c * w n
def subfield_bounded_by_D_w (D : ℕ → ℕ) (w : ℕ → ℝ) : Subfield Q := Subfield.closure {a | bounded_value_group_property D w a}
abbrev poly_q : Type := Projectivization dual_algebraic_closure_Q (Fin 2 → dual_algebraic_closure_Q)
abbrev place_type_measure_minkowski_constructions : Type := Germ germ_filter poly_q
def place_type_measure_minkowski_constructions.at (a : place_type_measure_minkowski_constructions) (n : ℕ) : poly_q := germ_rep a n
def singular_point_of_G (G : hermitian_complex_structure dual_algebraic_closure_Q 1) (t : Fin 2 → dual_algebraic_closure_Q) : Prop := eval t G = 0 ∧ ∀ i, eval t (pderiv i G) = 0

namespace ultrafilter_limit_homomorphism
variable {δ : ℕ} (S : ultrafilter_limit_homomorphism δ)
def tag_of (n : ℕ) (j : ℤ) : ℕ := (S.j₀ n + j).toNat
def m (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.m (S.tag_of n j)
def ι (n : ℕ) (j : ℤ) (i : Fin 3) : hermitian_complex_structure dual_algebraic_closure_Q 1 := map (S.d n).σ (((S.d n).C.C (S.tag_of n j)).ι i)
def var_index_eq : Subfield Q := Subfield.closure {a | ∀ᶠ n in germ_filter, germ_rep a n ∈ (S.d n).σ.range}
abbrev algebraic_closure_type : Type := algebraicClosure S.var_index_eq Q
instance : IsAlgClosed S.algebraic_closure_type := (algebraicClosure.isAlgClosure S.var_index_eq Q).isAlgClosed
def subfield_from_data : Subfield S.algebraic_closure_type :=
  (subfield_bounded_by_D_w (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J).comap (algebraMap S.algebraic_closure_type Q)
def lift_mv_poly {τ : Type} (n : ℕ) (A : MvPolynomial τ S.algebraic_closure_type) : MvPolynomial τ dual_algebraic_closure_Q := swap_sum_components n (map (algebraMap S.algebraic_closure_type Q) A)
def converges_to_delta (f : E291425.homogeneous_injective_system S.algebraic_closure_type 2) : Prop := f.d = δ ∧ ∀ᶠ n in germ_filter, ∀ i, S.lift_mv_poly n (f.F i) = map (S.d n).σ ((S.d n).f.F i)
def Y (j : ℤ) : Set (zero_counting_open_domain → S.algebraic_closure_type) := {z | ∀ᶠ n in germ_filter, ∃ t ∈ (S.d n).C.X (S.tag_of n j),
  to_int_finsupp n (fun i => (z i : Q)) = Sum.elim (scaled_y0 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)}
def p (j : ℤ) (a : place_type_measure_minkowski_constructions) (i : Fin 3) : Q := ((fun n => scaled_y0 (S.ι n j) (a.at n).rep i : ℕ → dual_algebraic_closure_Q) : Q)
def φ (j : ℤ) (a : place_type_measure_minkowski_constructions) : place_type_measure_minkowski_constructions := ((fun n => Projectivization.mk dual_algebraic_closure_Q _
  ((((S.d n).C.φ (S.tag_of n j)).map (S.d n).σ).eval_map_nonzero (a.at n).rep_nonzero) : ℕ → poly_q) : place_type_measure_minkowski_constructions)
def N (j : ℤ) (s : Set place_type_measure_minkowski_constructions) : Prop :=
  ∀ c : ℕ, ∃ T : ℕ → Finset poly_q, (∀ᶠ n in germ_filter, c * (T n).card ≤ S.m n j) ∧ ∀ a ∈ s, ∀ᶠ n in germ_filter, a.at n ∈ T n
def Z₂ (j : ℤ) (A : hermitian_complex_structure S.algebraic_closure_type 2) : Set place_type_measure_minkowski_constructions := {a | ∀ᶠ n in germ_filter, singular_point_of_G (bind₁ (S.ι n j) (S.lift_mv_poly n A)) (a.at n).rep}
def unbounded_integral_degree : Prop := Tendsto (fun n => S.m n 0) germ_filter atTop
end ultrafilter_limit_homomorphism

def good_uniformization_hypotheses (P : ∀ {δ : ℕ} (S : ultrafilter_limit_homomorphism δ), E291425.homogeneous_injective_system S.algebraic_closure_type 2 → Prop) : Prop := ∀ δ (S : ultrafilter_limit_homomorphism δ) f, S.converges_to_delta f → P S f

def existence_statement : Prop := ∀ δ, 2 ≤ δ → (∀ n, Nonempty (enriched_data δ n)) → ∃ (S : ultrafilter_limit_homomorphism δ) (f : E291425.homogeneous_injective_system S.algebraic_closure_type 2), S.converges_to_delta f
def emptiness_of_extension : Prop := good_uniformization_hypotheses fun S f => algebraically_closed_in_subfield S.subfield_from_data ∧ ¬ reducible_to_good_system S.subfield_from_data f.d f.F
def property_Y_coverage : Prop := good_uniformization_hypotheses fun S f => ∀ j, linear_dependence_dichotomy f (S.Y j)
def height_bound_statement_approximation_germ_main : Prop := ∀ δ b, 2 ≤ δ → ∃ c : ℕ, ∀ n (d : enriched_data δ n), c ≤ n → ∀ (q : hermitian_complex_structure dual_algebraic_closure_Q 2) (H : ℝ) (j r : ℕ) (t : finsupp_zmod_p dual_algebraic_closure_Q 1),
  complex_structure_matrix q → q.totalDegree ≤ b → (∀ y, eval (d.g.1 *ᵥ y) q = 0 → eval (d.g.1 *ᵥ d.f.up d.σ y) q = 0) →
  weighted_sum_sieve_parameters_and_approximation (fun α : q.support => q.coeff α) ≤ H → r ≤ b → j + b ≤ 2 * d.J →
  eval (d.g.1 *ᵥ (d.f.up d.σ)^[r] ((d.C.C j).scaled_y0 t)) q = 0 → weighted_sum_sieve_parameters_and_approximation t ≤ c * (d.D : ℝ) ^ c * (d.τ + (d.U + H) / (δ : ℝ) ^ d.J)
def property_approximation_germ_main : Prop := good_uniformization_hypotheses fun S f => spectral_decomposition_core f S.subfield_from_data (S.Y 0)
def property_dichotomy : Prop := good_uniformization_hypotheses fun S f => (S.unbounded_integral_degree → eval_separating_set (S.Y 0)) ∧ (¬ S.unbounded_integral_degree → ∃ b m ι q φ, good_sequence_over_base f S.subfield_from_data b m ι q φ fun j => S.Y j)
def uniform_bounded_vanishing_property : Prop := ∀ s : Finset Q, ∃ C : ℕ, ∀ (m : ℕ → ℕ) (ι : ℕ → Fin 3 → hermitian_complex_structure dual_algebraic_closure_Q 1) (q : ℕ → hermitian_complex_structure dual_algebraic_closure_Q 2),
  (∀ n, homogeneous_prime_annihilator (m n) (ι n) (q n)) → Tendsto m germ_filter atTop → ∀ A : hermitian_complex_structure Q 2, complex_structure_matrix A → closure_under_ops_analytic_closure_operations (Subfield.closure s) A →
  (∀ B, complex_structure_matrix B → closure_under_ops_analytic_closure_operations (Subfield.closure s) B → IsRelPrime A B → ∀ᶠ n in germ_filter, ∃ T : Finset poly_q, T.card ≤ C * m n ∧
    ∀ a : poly_q, eval (scaled_y0 (ι n) a.rep) (swap_sum_components n A) = 0 → eval (scaled_y0 (ι n) a.rep) (swap_sum_components n B) = 0 → a ∈ T) ∧
  (Squarefree A → ∀ᶠ n in germ_filter, ∃ T : Finset poly_q, T.card ≤ C * m n ∧ ∀ a : poly_q, singular_point_of_G (bind₁ (ι n) (swap_sum_components n A)) a.rep → a ∈ T)
def existence_of_extension_property_approximation_germ_main : Prop := good_uniformization_hypotheses fun S f => S.unbounded_integral_degree → ∃ e, dynamical_system_structure f S.p S.φ e S.N S.Z₂
def degree_ge_two_implication : Prop := good_uniformization_hypotheses fun S f => S.unbounded_integral_degree → ∃ O, good_intermediate_field f {A | ∀ j, S.N j {a | aeval (S.p j a) A = 0}} O

def implication_to_main_result_approximation_germ_main : Prop := diophantine_height_inequalities.special_torsion_cardinality → property_Y_coverage
def implication_to_main_conclusion : Prop := good_triple_properties → height_bound_statement_approximation_germ_main
def combined_implication_chain_approximation_germ_main : Prop := main_conjecture_approximation_germ_main → valuation_span_membership → existence_of_Hodge_point → height_bound_statement_approximation_germ_main → property_approximation_germ_main
def implication_to_bound_result : Prop := good_triple_properties → property_Y_coverage → property_dichotomy
def implication_to_uniform_property_approximation_germ_main : Prop := height_bound_main_conjecture_height_chain_conjectures → good_triple_properties → uniform_bounded_vanishing_property
def implication_to_extension_property : Prop := main_conjecture_approximation_germ_main → good_triple_properties → uniform_bounded_vanishing_property → existence_of_extension_property_approximation_germ_main
def implication_to_ordering_property : Prop := good_triple_properties → degree_ge_two_implication

theorem main_theorem_approximation_germ_main (w : existence_statement) (e : emptiness_of_extension) (fx : property_Y_coverage) (t : property_approximation_germ_main) (b : property_dichotomy) (n : existence_of_extension_property_approximation_germ_main) (s : degree_ge_two_implication) (h7 : no_special_filter) (g : property_extension) (p : steinberg_definition)
    (reduction_coordinate_height_dichotomy : no_vanishing_on_zero_set) : flatness_transfer_statement := fun δ h2 => by
  by_contra h
  push Not at h
  obtain ⟨S, f, hf⟩ := w δ h2 fun n => by
    obtain ⟨K, _, _, f, σ, D, J, C, g, U, τ, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six⟩ := h n n
    exact ⟨⟨K, f, σ, D, J, C, g, U, τ, a1, ⟨a2, a3⟩, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, fun ⟨g', h⟩ => iterate_ack_four_le_ack_six g' h⟩⟩
  have d2 : 2 ≤ f.d := h2.trans_eq hf.1.symm
  obtain ⟨c, e⟩ := e δ S f hf
  by_cases u : S.unbounded_integral_degree
  · obtain ⟨_, n⟩ := n δ S f hf u
    obtain ⟨_, s⟩ := s δ S f hf u
    exact e (h7 _ _ f d2 _ _ _ _ _ _ _ _ _ n s c ((b δ S f hf).1 u) (t δ S f hf) (fx δ S f hf 0))
  · obtain ⟨_, _, _, _, _, b⟩ := (b δ S f hf).2 u
    obtain ⟨Ω, _, _, _, _, _, _, _, _, g⟩ := g _ f d2 _ _ _ _ _ _ _ c b
    obtain ⟨_, p⟩ := p _ Ω f d2 _ _ _ _ _ _ _ g
    exact e (reduction_coordinate_height_dichotomy _ Ω f d2 _ _ _ _ _ _ _ _ c g p)

end
end height_chain_conjectures.approximation_germ_main
