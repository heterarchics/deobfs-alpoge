import Mathlib
import Proofs.ideal_transcendence_geometry
import Proofs.hyperfilter_growth_bounds
import Proofs.analytic_cover_properties
import Proofs.weighted_norm_convergence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.GL

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

structure quaternion_structure where
  n : ℕ
  quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)
  a : Fin n → Fin n
  main_structure_valuation_subgroup_factorization : Finset (Fin n)
  h_idempotent_11 : ∀ i, a (a i) = a i
  index_membership_2 : ∀ i, a i ∈ main_structure_valuation_subgroup_factorization → i ∈ main_structure_valuation_subgroup_factorization

abbrev holomorphic_function (n : ℕ) : Type := Fin n × Fin 2 × Fin 2

abbrev gl_int_matrix (n : ℕ) : Type := Fin n → Matrix (Fin 2) (Fin 2) ℤ

abbrev gl_poly_matrix (n : ℕ) : Type := ℕ → X n 0 → gl_int_matrix n

def toC {n : ℕ} (g : gl_int_matrix n) : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => (g i).map (fun x : ℤ => (x : ℂ))

def toR {n : ℕ} (g : gl_int_matrix n) : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i => (g i).map (fun x : ℤ => (x : ℝ))

def matrix_entry_extractor {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : holomorphic_function n → ℂ :=
  fun e => G e.1 e.2.1 e.2.2

def gl_matrix_entry_extraction {n : ℕ} (g : gl_int_matrix n) : holomorphic_function n → ℂ := matrix_entry_extractor (toC g)

def bounded_matrix_config (D : quaternion_structure) (T : ℝ) (N : Fin D.n → ℕ) (g : gl_int_matrix D.n) (z : Fin D.n → ℂ) : Prop :=
  (∀ (i : Fin D.n) (r s : Fin 2), |((g i r s : ℤ) : ℝ)| ≤ T) ∧ (∀ i, (g i).det = (N i : ℤ)) ∧
    morse_condition D.quadratic_form_bound_span D.a D.main_structure_valuation_subgroup_factorization (toR g) z

def spectral_decomposition_core (T : ℕ → ℝ) : Prop := Tendsto T good_element_structure_graded_factorization_step atTop ∧ ∀ m, 1 ≤ T m

def diophantine_sieve_existence (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n) : Prop :=
  is_pull_family S (fun m x => bounded_matrix_config D (T m) (N m) (g m x) x.1 ∧ ¬ is_good_embedding_p_adic_galois_framework D.quadratic_form_bound_span D.a D.main_structure_valuation_subgroup_factorization x.1)

def eventually_constant_family {n : ℕ} (S : finite_set_sequence_pair n 0) (g : gl_poly_matrix n) : Prop :=
  ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ g₀ : gl_int_matrix n, ∀ x ∈ S m, g m x = g₀

def bounded_degree_vanishing_gluing_data_and_stability {n : ℕ} (δ : ℕ) (S : finite_set_sequence_pair n 0) (g : gl_poly_matrix n) (J : Finset (holomorphic_function n)) : Prop :=
  ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ G : MvPolynomial (holomorphic_function n) ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (gl_matrix_entry_extraction (g m x)) G = 0

def some_degree_vanishing {n : ℕ} (S : finite_set_sequence_pair n 0) (g : gl_poly_matrix n) (J : Finset (holomorphic_function n)) : Prop := ∃ δ : ℕ, bounded_degree_vanishing_gluing_data_and_stability δ S g J

def vanishing_on_large_subsets {n : ℕ} (S : finite_set_sequence_pair n 0) (g : gl_poly_matrix n) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset (holomorphic_function n), J.card = k + 1 → bounded_degree_vanishing_gluing_data_and_stability δ S g J

def remove_variable_part {n : ℕ} (j : holomorphic_function n) (G : MvPolynomial (holomorphic_function n) ℂ) : MvPolynomial (holomorphic_function n) ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

def contradiction_implies_main_result : Prop :=
  (∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n),
    spectral_decomposition_core T → diophantine_sieve_existence D T N S g → growth_param_conditions T S → False) → ideal_geometry_conjectures.main_counting_conjecture

def spec_condition_a (D : quaternion_structure) : Finset (Fin D.n) := Finset.univ.filter (fun i => D.a i = i ∧ i ∉ D.main_structure_valuation_subgroup_factorization)

def galois_equivariance_g2_g3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ((N.divisors.card : ℕ) : ℝ) ≤ C * (N : ℝ) ^ ε

def refinement_with_imaginary_split : Prop :=
  finite_cover_decomposition_property → ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n),
    spectral_decomposition_core T → diophantine_sieve_existence D T N S g → growth_param_conditions T S →
    ∃ (S' : finite_set_sequence_pair D.n 0) (Ti : Finset (Fin D.n)), good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ Ti ⊆ spec_condition_a D ∧
      is_pull_family S' (fun m x => ∀ i ∈ spec_condition_a D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

def cm_invariants_algebraic : Prop :=
  ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n)
    (Ti : Finset (Fin D.n)), spectral_decomposition_core T → diophantine_sieve_existence D T N S g → Ti ⊆ spec_condition_a D →
    is_pull_family S (fun m x => ∀ i ∈ spec_condition_a D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti)) →
    is_pull_family S (fun m x => ∀ i : Fin D.n,
      (D.a i ∈ Ti → g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) ∧
      (D.a i ∉ Ti → ‖x.1 i‖ ≤ T m ^ 6))

def constant_diagonal_entries : Prop :=
  finite_cover_decomposition_property → small_cover_decomposition_property → galois_equivariance_g2_g3 → ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0)
    (g : gl_poly_matrix D.n) (I : Finset (Fin D.n)), spectral_decomposition_core T → diophantine_sieve_existence D T N S g → growth_param_conditions T S →
    is_pull_family S (fun m x => ∀ i ∈ I, g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) →
    ∃ (S' : finite_set_sequence_pair D.n 0) (twisted_section indicator_vec : ℕ → Fin D.n → ℤ), good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧
      is_pull_family S' (fun m x => ∀ i ∈ I, g m x i 0 0 = twisted_section m i ∧ g m x i 1 1 = indicator_vec m i)

def fundamental_strip (D : quaternion_structure) (T : ℕ → ℝ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n) (I : Finset (Fin D.n))
    (twisted_section indicator_vec : ℕ → Fin D.n → ℤ) : Prop :=
  (∀ i, i ∈ I ↔ D.a i ∈ I) ∧ Disjoint I D.main_structure_valuation_subgroup_factorization ∧
    is_pull_family S (fun m x => ∀ i : Fin D.n,
      (i ∈ I → g m x i 1 0 = 0 ∧ g m x i 0 0 = twisted_section m i ∧ g m x i 1 1 = indicator_vec m i) ∧
      (i ∉ I → ‖x.1 i‖ ≤ T m ^ 6))

def loc_approximating_set {n : ℕ} (T : ℕ → ℝ) (S : finite_set_sequence_pair n 0) : Set (Fin n → ℚ) :=
  {μ | ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ c : ℝ, ∀ x ∈ S m,
    |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η}

def Loc {n : ℕ} (T : ℕ → ℝ) (S : finite_set_sequence_pair n 0) : Submodule ℚ (Fin n → ℚ) where
  carrier := loc_approximating_set T S
  zero_mem' := by
    intro η _
    refine ⟨0, Filter.Eventually.of_forall fun m => ⟨0, fun x _ => ?_⟩⟩
    simp
  add_mem' := by
    intro μ ν hμ hν η hη
    obtain ⟨C1, h1⟩ := hμ η hη
    obtain ⟨main_rank_bound, h2⟩ := hν η hη
    refine ⟨C1 + main_rank_bound, (h1.and h2).mono fun m hm => ?_⟩
    obtain ⟨⟨c1, hc1⟩, ⟨c2, norm_inv_two_complex_le_one⟩⟩ := hm
    refine ⟨c1 + c2, fun x hx => ?_⟩
    have e : ∑ j, (((μ + ν) j : ℚ) : ℝ) * (x.1 j).im =
        (∑ j, (μ j : ℝ) * (x.1 j).im) + ∑ j, (ν j : ℝ) * (x.1 j).im := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Rat.cast_add, add_mul]
    have a1 := abs_le.mp (hc1 x hx)
    have a2 := abs_le.mp (norm_inv_two_complex_le_one x hx)
    have e2 : (C1 + main_rank_bound) * T m ^ η = C1 * T m ^ η + main_rank_bound * T m ^ η := by ring
    rw [e, abs_le, e2]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  smul_mem' := by
    intro q μ hμ η hη
    obtain ⟨C, h⟩ := hμ η hη
    refine ⟨|(q : ℝ)| * C, h.mono fun m hm => ?_⟩
    obtain ⟨c, hc⟩ := hm
    refine ⟨(q : ℝ) * c, fun x hx => ?_⟩
    have e : ∑ j, (((q • μ) j : ℚ) : ℝ) * (x.1 j).im = (q : ℝ) * ∑ j, (μ j : ℝ) * (x.1 j).im := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
      ring
    rw [e, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc x hx) (abs_nonneg _)

def loc_stability {n : ℕ} (T : ℕ → ℝ) (S : finite_set_sequence_pair n 0) : Prop :=
  ∀ S' : finite_set_sequence_pair n 0, good_decomposition_data_basis_existence_decomposition S' S → growth_param_conditions T S' → Loc T S' = Loc T S

def loc_stability_existence : Prop :=
  ∀ (n : ℕ) (T : ℕ → ℝ) (S : finite_set_sequence_pair n 0), growth_param_conditions T S → ∃ S' : finite_set_sequence_pair n 0, good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ loc_stability T S'

theorem loc_stability_transitive {n : ℕ} {T : ℕ → ℝ} {S S' : finite_set_sequence_pair n 0} (h : loc_stability T S) (hs : good_decomposition_data_basis_existence_decomposition S' S)
    (hb : growth_param_conditions T S') : loc_stability T S' :=
  fun S'' hs' hb' => (h S'' (fun m => (hs' m).trans (hs m)) hb').trans (h S' hs hb).symm

def separation_existence_statement : Prop :=
  finite_cover_decomposition_property → ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n),
    spectral_decomposition_core T → diophantine_sieve_existence D T N S g → growth_param_conditions T S → loc_stability T S →
    ∃ S' : finite_set_sequence_pair D.n 0, good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ ∀ j : Fin D.n,
      (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S → is_pull_family S' (fun m x => auxiliary_structure_hypotheses_transcendence_flatness_framework T m < (x.1 j).im)

def fixed_point_matrix_condition (D : quaternion_structure) (G : Fin D.n → Matrix (Fin 2) (Fin 2) ℂ) (z : Fin D.n → ℂ) : Prop :=
  componentwise_lift z ∈ variety_of_polynomial_system D.quadratic_form_bound_span ∧ ∀ i : Fin D.n, 0 < (z i).im ∧ (G i).det ≠ 0 ∧
    G i 0 0 * z (D.a i) + G i 0 1 = z i * (G i 1 0 * z (D.a i) + G i 1 1) ∧
    (i ∈ D.main_structure_valuation_subgroup_factorization → G i 1 0 ≠ 0)

structure embedding_data_multivariate_system_framework (D : quaternion_structure) where
  analytic_with_poly_derivatives : ℕ
  ℓ : ℕ
  embedding_dim : ℕ
  le_add_dup : ℕ
  emb : ℕ → X D.n 0 → X analytic_with_poly_derivatives ℓ
  choose_gal_lift : ℕ → X analytic_with_poly_derivatives ℓ → Fin D.n → Matrix (Fin 2) (Fin 2) ℂ
  zeta : ℕ → X analytic_with_poly_derivatives ℓ → Fin D.n → ℂ
  f : Fin le_add_dup → ℕ → X analytic_with_poly_derivatives ℓ → ℂ
  h : ℕ → X analytic_with_poly_derivatives ℓ →ₗ[ℂ] (Fin embedding_dim → ℂ)
  eg : holomorphic_function D.n → Fin analytic_with_poly_derivatives
  g_at_base : ℕ → holomorphic_function D.n → ℤ
  compatible_embedding_structure : Fin ℓ → Fin D.n → ℚ

open Classical in
def embedding_data_multivariate_system_framework.pushforward_x {D : quaternion_structure} (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D) (S : finite_set_sequence_pair D.n 0) : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ :=
  fun m => (S m).image (period_domain_seminorm_axiom_bundle.emb m)

open Classical in
def embedding_data_multivariate_system_framework.pull {D : quaternion_structure} (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D) (S : finite_set_sequence_pair D.n 0) (S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ) : finite_set_sequence_pair D.n 0 :=
  fun m => (S m).filter (fun x => period_domain_seminorm_axiom_bundle.emb m x ∈ S' m)

structure embedding_data_multivariate_system_framework.Spec {D : quaternion_structure} (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0)
    (g : gl_poly_matrix D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : holomorphic_function D.n → ℕ → MvPolynomial (holomorphic_function D.n) ℂ) : Prop where
  inj : ∀ m, Set.InjOn (period_domain_seminorm_axiom_bundle.emb m) (S m : Set (X D.n 0))
  base : Base T (period_domain_seminorm_axiom_bundle.pushforward_x S)
  analytic_factorization_3 : ∀ i, has_analytic_factorization T (period_domain_seminorm_axiom_bundle.pushforward_x S) (period_domain_seminorm_axiom_bundle.f i)
  is_pull_family_cond : ∀ i, is_pull_family (period_domain_seminorm_axiom_bundle.pushforward_x S) (fun m x => period_domain_seminorm_axiom_bundle.f i m x = 0)
  eval_polarization : ∀ e, ∃ i, ∀ m x, period_domain_seminorm_axiom_bundle.f i m x = MvPolynomial.eval (matrix_entry_extractor (period_domain_seminorm_axiom_bundle.choose_gal_lift m x)) (Pm e m)
  gal_lift_eq_embedding : ∀ m, ∀ x ∈ S m, period_domain_seminorm_axiom_bundle.choose_gal_lift m (period_domain_seminorm_axiom_bundle.emb m x) = toC (g m x)
  zeta_emb_eq : ∀ m, ∀ x ∈ S m, period_domain_seminorm_axiom_bundle.zeta m (period_domain_seminorm_axiom_bundle.emb m x) = x.1
  eg_injective : Function.Injective period_domain_seminorm_axiom_bundle.eg
  h_gal_lift_eq_2 : ∀ m x (e : holomorphic_function D.n),
    matrix_entry_extractor (period_domain_seminorm_axiom_bundle.choose_gal_lift m x) e = (period_domain_seminorm_axiom_bundle.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (period_domain_seminorm_axiom_bundle.eg e)
  laurent_exists : ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ (obtain_laurent : Fin D.n → ℂ) (int_lattice_subgroup : X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
    (∀ x, period_domain_seminorm_axiom_bundle.zeta m x = obtain_laurent + int_lattice_subgroup x) ∧ ∀ x, ‖int_lattice_subgroup x‖ ≤ T m ^ C * ‖x‖
  ad_single_basis_image : ∀ m x, x.2 = fun i => ∑ j, ((period_domain_seminorm_axiom_bundle.compatible_embedding_structure i j : ℚ) : ℂ) * period_domain_seminorm_axiom_bundle.zeta m x j
  eq_drop : period_domain_seminorm_axiom_bundle.ℓ + Module.finrank ℚ Λ = D.n
  not_in_lambda : ∀ κ : Fin period_domain_seminorm_axiom_bundle.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • period_domain_seminorm_axiom_bundle.compatible_embedding_structure i) ∉ Λ
  w_bound_2 : period_domain_seminorm_axiom_bundle.embedding_dim ≤ period_domain_seminorm_axiom_bundle.ℓ
  h_eventually_equal : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m, ∀ x' ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m, period_domain_seminorm_axiom_bundle.h m x = period_domain_seminorm_axiom_bundle.h m x'
  h_bound : period_domain_seminorm_axiom_bundle.embedding_dim = period_domain_seminorm_axiom_bundle.ℓ → ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x x' : X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖period_domain_seminorm_axiom_bundle.h m x - period_domain_seminorm_axiom_bundle.h m x'‖)
  encode : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x₀ ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m, ∀ᶠ x in 𝓝 x₀, (∀ i, period_domain_seminorm_axiom_bundle.f i m x = 0) →
    period_domain_seminorm_axiom_bundle.h m x = period_domain_seminorm_axiom_bundle.h m x₀ → fixed_point_matrix_condition D (period_domain_seminorm_axiom_bundle.choose_gal_lift m x) (period_domain_seminorm_axiom_bundle.zeta m x)
  semitriviality_mod_p : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x₀ ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m, ∀ᶠ x in 𝓝 x₀, (∀ i, period_domain_seminorm_axiom_bundle.f i m x = 0) →
    period_domain_seminorm_axiom_bundle.h m x = period_domain_seminorm_axiom_bundle.h m x₀ → period_domain_seminorm_axiom_bundle.choose_gal_lift m x = period_domain_seminorm_axiom_bundle.choose_gal_lift m x₀ → period_domain_seminorm_axiom_bundle.zeta m x = period_domain_seminorm_axiom_bundle.zeta m x₀ → x = x₀

def ad_cubed_eq_ad : Prop :=
  finite_cover_decomposition_property → small_cover_decomposition_property → ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n)
    (I : Finset (Fin D.n)) (twisted_section indicator_vec : ℕ → Fin D.n → ℤ),
    spectral_decomposition_core T → diophantine_sieve_existence D T N S g → growth_param_conditions T S → fundamental_strip D T S g I twisted_section indicator_vec →
    (∀ j : Fin D.n, (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S →
      is_pull_family S (fun m x => auxiliary_structure_hypotheses_transcendence_flatness_framework T m < (x.1 j).im)) →
    ∀ (Pm : holomorphic_function D.n → ℕ → MvPolynomial (holomorphic_function D.n) ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, is_pull_family S (fun m x => MvPolynomial.eval (gl_matrix_entry_extraction (g m x)) (Pm e m) = 0)) →
    ∃ (S' : finite_set_sequence_pair D.n 0) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D), good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ period_domain_seminorm_axiom_bundle.Spec T N S' g (Loc T S) Pm

def concentration_statement : Prop :=
  finite_cover_decomposition_property → small_cover_decomposition_property → ∀ (α : Type) (T : ℕ → ℝ), spectral_decomposition_core T → ∀ (S : finite_set_sequence α) (k : ℕ)
    (φ : Fin k → ℕ → α → ℂ),
    (∀ i, ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C * T m ^ η) →
    growth_param_conditions T S → ∃ (S' : finite_set_sequence α) (x0 : ℕ → α) (η' : ℝ), good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ 0 < η' ∧
      (∀ᶠ m in good_element_structure_graded_factorization_step, x0 m ∈ S' m) ∧ ∀ i, is_pull_family S' (fun m x => ‖φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η'))

def analytic_composition_statement : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), spectral_decomposition_core T → ∀ S : finite_set_sequence_pair N ℓ, Base T S →
    ∀ (obtain_laurent : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ),
      AnalyticOnNhd ℂ φ (Metric.ball 0 1) →
      ((κ' = 0 ∧ ∀ᶠ m in good_element_structure_graded_factorization_step, ‖exp_decay_factor (obtain_laurent m)‖ ≤ 1 / 2) ∨
        is_pull_family S (fun m x => auxiliary_structure_hypotheses_transcendence_flatness_framework T m < (obtain_laurent m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) →
      has_analytic_factorization T S (fun m x => φ (exp_decay_factor (obtain_laurent m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i)))

def rational_span_statement : Prop :=
  ∀ (n ℓ : ℕ) (T : ℕ → ℝ), spectral_decomposition_core T → ∀ (ε : ℕ → Fin n → Fin ℓ → ℚ) (d0 : ℕ), 1 ≤ d0 →
    (∀ m i l, ∃ z : ℤ, (d0 : ℚ) * ε m i l = z) →
    ∀ C : ℝ, (∀ᶠ m in good_element_structure_graded_factorization_step, ∀ i l, |((ε m i l : ℚ) : ℝ)| ≤ C * T m) →
    ∃ (embedding_dim : ℕ) (full_sum_bounds_and_degree_inequality : Fin embedding_dim → Fin n) (ρ : ℕ → Fin n → Fin embedding_dim → ℚ), embedding_dim ≤ ℓ ∧
      (∀ᶠ m in good_element_structure_graded_factorization_step, ∀ i, ε m i = ∑ k, ρ m i k • ε m (full_sum_bounds_and_degree_inequality k)) ∧
      (embedding_dim = ℓ → ∃ C' : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ E : Fin ℓ → ℂ,
        ‖E‖ ≤ T m ^ C' * ‖fun k => ∑ l, ((ε m (full_sum_bounds_and_degree_inequality k) l : ℚ) : ℂ) * E l‖)

def rational_submodule_basis_decomposition_gluing_data_and_stability : Prop :=
  ∀ (n : ℕ) (Λ : Submodule ℚ (Fin n → ℚ)),
    ∃ (s' ℓ : ℕ) (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
      (κ' : Fin n → Fin ℓ → ℚ),
      s' + ℓ = n ∧ LinearIndependent ℚ μ ∧ Submodule.span ℚ (Set.range μ) = Λ ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i) ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) ∈ Λ ↔ κ' j = 0) ∧
      (∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) ∧
      ∀ u : Fin s' → ℂ, Function.Injective fun inj_pair_variable : (Fin s' → ℂ) × (Fin ℓ → ℂ) =>
        fun j => ∑ i, ((κ j i : ℚ) : ℂ) * (u i + inj_pair_variable.1 i) + ∑ i, ((κ' j i : ℚ) : ℂ) * inj_pair_variable.2 i

def main_implication_chain_gluing_data_and_stability : Prop :=
  concentration_statement → analytic_composition_statement → rational_span_statement → rational_submodule_basis_decomposition_gluing_data_and_stability → ideal_geometry_conjectures.F.sum_closure_property_analytic_properties_cover_refinement → ideal_geometry_conjectures.F.main_theorem_chain_1_elliptic_curve_torsion_height_bounds → ideal_geometry_conjectures.F.closure_under_scalar_mult_analytic_properties_cover_refinement → ideal_geometry_conjectures.F.constants_and_coordinates_in_class_analytic_properties_cover_refinement → ideal_geometry_conjectures.F.invariance_under_refinement → ad_cubed_eq_ad

def encoding_pullback_properties : Prop :=
  ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : holomorphic_function D.n → ℕ → MvPolynomial (holomorphic_function D.n) ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D),
    spectral_decomposition_core T → period_domain_seminorm_axiom_bundle.Spec T N S g Λ Pm →
    (growth_param_conditions T S → growth_param_conditions T (period_domain_seminorm_axiom_bundle.pushforward_x S)) ∧
    (∀ (k : ℕ) (h_k_bound_2 : Fin k → holomorphic_function D.n), is_pull_family (period_domain_seminorm_axiom_bundle.pushforward_x S) (integrality_on_coordinates T (period_domain_seminorm_axiom_bundle.eg ∘ h_k_bound_2))) ∧
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) → growth_param_conditions T S' →
      good_decomposition_data_basis_existence_decomposition (period_domain_seminorm_axiom_bundle.pull S S') S ∧ growth_param_conditions T (period_domain_seminorm_axiom_bundle.pull S S')

def encoding_local_membership : Prop :=
  ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : holomorphic_function D.n → ℕ → MvPolynomial (holomorphic_function D.n) ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D),
    spectral_decomposition_core T → period_domain_seminorm_axiom_bundle.Spec T N S g Λ Pm → ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) → rational_linear_form_bounded T S' →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (period_domain_seminorm_axiom_bundle.pull S S')

def concentration_implies_locality : Prop :=
  ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : holomorphic_function D.n → ℕ → MvPolynomial (holomorphic_function D.n) ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D),
    spectral_decomposition_core T → period_domain_seminorm_axiom_bundle.Spec T N S g Λ Pm → period_domain_seminorm_axiom_bundle.embedding_dim = period_domain_seminorm_axiom_bundle.ℓ → 0 < period_domain_seminorm_axiom_bundle.ℓ →
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) →
    (∀ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ t0 : Fin period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (period_domain_seminorm_axiom_bundle.pull S S')

def encoding_degree_bound_transfer : Prop :=
  ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : holomorphic_function D.n → ℕ → MvPolynomial (holomorphic_function D.n) ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D),
    spectral_decomposition_core T → period_domain_seminorm_axiom_bundle.Spec T N S g Λ Pm → ∀ (k : ℕ) (h_k_bound_2 : Fin k → holomorphic_function D.n), Function.Injective h_k_bound_2 →
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) →
    (∃ Dg : ℕ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i))) G = 0) →
    some_degree_vanishing (period_domain_seminorm_axiom_bundle.pull S S') g (Finset.univ.image h_k_bound_2)

def form_preservation_diophantine : Prop :=
  ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : holomorphic_function D.n → ℕ → MvPolynomial (holomorphic_function D.n) ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D),
    period_domain_seminorm_axiom_bundle.Spec T N S g Λ Pm →
    ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x ∈ S m, ∀ y : ℂ → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, AnalyticAt ℂ y 0 → y 0 = period_domain_seminorm_axiom_bundle.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, period_domain_seminorm_axiom_bundle.f i m (y s) = 0) ∧ period_domain_seminorm_axiom_bundle.h m (y s) = period_domain_seminorm_axiom_bundle.h m (period_domain_seminorm_axiom_bundle.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), period_domain_seminorm_axiom_bundle.zeta m (y s) = x.1) →
      (∀ e e' : holomorphic_function D.n, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![matrix_entry_extractor (period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s)) e, matrix_entry_extractor (period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s)) e'] H = 0) →
      is_good_embedding_p_adic_galois_framework D.quadratic_form_bound_span D.a D.main_structure_valuation_subgroup_factorization x.1

def analytic_local_uniqueness : Prop :=
  ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : holomorphic_function D.n → ℕ → MvPolynomial (holomorphic_function D.n) ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D),
    period_domain_seminorm_axiom_bundle.Spec T N S g Λ Pm →
    ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x ∈ S m, ∀ y : ℂ → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, ContinuousAt y 0 → y 0 = period_domain_seminorm_axiom_bundle.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, period_domain_seminorm_axiom_bundle.f i m (y s) = 0) ∧ period_domain_seminorm_axiom_bundle.h m (y s) = period_domain_seminorm_axiom_bundle.h m (period_domain_seminorm_axiom_bundle.emb m x) ∧
        period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s) = period_domain_seminorm_axiom_bundle.choose_gal_lift m (period_domain_seminorm_axiom_bundle.emb m x) ∧ period_domain_seminorm_axiom_bundle.zeta m (y s) = period_domain_seminorm_axiom_bundle.zeta m (period_domain_seminorm_axiom_bundle.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = period_domain_seminorm_axiom_bundle.emb m x

theorem analytic_local_uniqueness_proof : analytic_local_uniqueness := by
  intro D T N S g Λ Pm period_domain_seminorm_axiom_bundle hF
  filter_upwards [hF.semitriviality_mod_p] with m hm
  intro x hx y hy hy0 homogeneous_form_eval_diophantine_approximation_main_2
  have hx' : period_domain_seminorm_axiom_bundle.emb m x ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m := by
    unfold embedding_data_multivariate_system_framework.pushforward_x
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (period_domain_seminorm_axiom_bundle.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), homogeneous_form_eval_diophantine_approximation_main_2] with s hs1 pfaffian_as_determinant_of_submatrix
  exact hs1 pfaffian_as_determinant_of_submatrix.1 pfaffian_as_determinant_of_submatrix.2.1 pfaffian_as_determinant_of_submatrix.2.2.1 pfaffian_as_determinant_of_submatrix.2.2.2

def prime_ideal_cardinality_bound_gluing_data_and_stability : Prop :=
  ∀ (n : ℕ) (eisenstein_lambert_series : Finset (holomorphic_function n)) (δ : ℕ), 1 ≤ δ → ∀ G : holomorphic_function n → MvPolynomial (holomorphic_function n) ℂ,
    (∀ j, j ∉ eisenstein_lambert_series → G j ≠ 0 ∧ (G j).vars ⊆ insert j eisenstein_lambert_series ∧ (G j).totalDegree ≤ δ) →
    ∀ Ps : Finset (Ideal (MvPolynomial (holomorphic_function n) ℂ)),
      (∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ eisenstein_lambert_series → G j ∈ P) ∧
        ∀ F : MvPolynomial (holomorphic_function n) ℂ, F.vars ⊆ eisenstein_lambert_series → F ∈ P → F = 0) →
      Ps.card ≤ δ ^ (4 * n)

theorem prime_ideal_bound_under_hypothesis (hC : ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework) : prime_ideal_cardinality_bound_gluing_data_and_stability := by
  intro n eisenstein_lambert_series δ hδ G hG Ps hPs
  have hG' : ∀ j, j ∉ eisenstein_lambert_series → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑eisenstein_lambert_series : Set (holomorphic_function n))) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC (holomorphic_function n) eisenstein_lambert_series δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial (holomorphic_function n) ℂ))) ⊆ ideal_geometry_conjectures.B.prime_avoidance_ideal_set eisenstein_lambert_series G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [ideal_geometry_conjectures.B.prime_avoidance_ideal_set, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  have hc : Fintype.card (holomorphic_function n) = 4 * n := by
    simp only [holomorphic_function, Fintype.card_prod, Fintype.card_fin]
    ring
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial (holomorphic_function n) ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (ideal_geometry_conjectures.B.prime_avoidance_ideal_set eisenstein_lambert_series G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card (holomorphic_function n) - eisenstein_lambert_series.card) := hcard
    _ ≤ δ ^ (4 * n) := Nat.pow_le_pow_right hδ (by rw [hc]; exact Nat.sub_le _ _)

def nonvanishing_after_removal {n : ℕ} (S : finite_set_sequence_pair n 0) (g : gl_poly_matrix n) (Pm : holomorphic_function n → ℕ → MvPolynomial (holomorphic_function n) ℂ)
    (eisenstein_lambert_series : Finset (holomorphic_function n)) : Prop :=
  ∀ j, j ∉ eisenstein_lambert_series → ∀ᶠ m in good_element_structure_graded_factorization_step, (Pm j m).vars ⊆ insert j eisenstein_lambert_series ∧
    ∀ x ∈ S m, MvPolynomial.eval (gl_matrix_entry_extraction (g m x)) (remove_variable_part j (Pm j m)) ≠ 0

def analytic_curve_with_fixed_coordinates {N ℓ a w_second k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w_second → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
      (fun i => (y u).1 (J i)) = fun i => x.1 (J i)

def analytic_section_with_additive_coordinates {N ℓ a w_second k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w_second → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
    ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
      (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

def no_encoding_contradiction : Prop :=
  form_preservation_diophantine → ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : holomorphic_function D.n → ℕ → MvPolynomial (holomorphic_function D.n) ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D)
    (k : ℕ) (h_k_bound_2 : Fin k → holomorphic_function D.n),
    spectral_decomposition_core T → diophantine_sieve_existence D T N S g → period_domain_seminorm_axiom_bundle.Spec T N S g Λ Pm → nonvanishing_after_removal S g Pm (Finset.univ.image h_k_bound_2) →
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) → growth_param_conditions T S' →
      is_pull_family S' (analytic_curve_with_fixed_coordinates period_domain_seminorm_axiom_bundle.f period_domain_seminorm_axiom_bundle.h (period_domain_seminorm_axiom_bundle.eg ∘ h_k_bound_2)) → False

def encoding_reduction_step : Prop :=
  prime_ideal_cardinality_bound_gluing_data_and_stability → form_preservation_diophantine → finite_cover_decomposition_property → ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0)
    (g : gl_poly_matrix D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : holomorphic_function D.n → ℕ → MvPolynomial (holomorphic_function D.n) ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D) (k : ℕ) (h_k_bound_2 : Fin k → holomorphic_function D.n)
    (δ : ℕ), 1 ≤ k → Function.Injective h_k_bound_2 → spectral_decomposition_core T → diophantine_sieve_existence D T N S g → period_domain_seminorm_axiom_bundle.Spec T N S g Λ Pm →
    nonvanishing_after_removal S g Pm (Finset.univ.image h_k_bound_2) → 1 ≤ δ → (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) → growth_param_conditions T S' →
      is_pull_family S' (analytic_section_with_additive_coordinates period_domain_seminorm_axiom_bundle.f period_domain_seminorm_axiom_bundle.h (period_domain_seminorm_axiom_bundle.eg ∘ h_k_bound_2)) →
      ∃ (S'' : finite_set_sequence_pair D.n 0) (g' : gl_poly_matrix D.n), good_decomposition_data_basis_existence_decomposition S'' (period_domain_seminorm_axiom_bundle.pull S S') ∧ growth_param_conditions T S'' ∧
        diophantine_sieve_existence D T N S'' g' ∧ eventually_constant_family S'' g'

def main_prop_definition_encoding_and_diophantine_reduction : Prop :=
  finite_cover_decomposition_property → ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n)
    (k : ℕ) (eisenstein_lambert_series : Finset (holomorphic_function D.n)), spectral_decomposition_core T → diophantine_sieve_existence D T N S g → growth_param_conditions T S → vanishing_on_large_subsets S g k →
    eisenstein_lambert_series.card = k →
    ∃ S' : finite_set_sequence_pair D.n 0, good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ (some_degree_vanishing S' g eisenstein_lambert_series ∨
      ∃ (Pm : holomorphic_function D.n → ℕ → MvPolynomial (holomorphic_function D.n) ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, is_pull_family S' (fun m x => MvPolynomial.eval (gl_matrix_entry_extraction (g m x)) (Pm e m) = 0)) ∧
        nonvanishing_after_removal S' g Pm eisenstein_lambert_series)

def gl_main_step_with_alternative : Prop :=
  ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n) (k : ℕ)
    (eisenstein_lambert_series : Finset (holomorphic_function D.n)), spectral_decomposition_core T → diophantine_sieve_existence D T N S g → growth_param_conditions T S → vanishing_on_large_subsets S g k → eisenstein_lambert_series.card = k →
    ∃ S' : finite_set_sequence_pair D.n 0, good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ 1 ≤ k ∧
      (some_degree_vanishing S' g eisenstein_lambert_series ∨ ∃ g' : gl_poly_matrix D.n, diophantine_sieve_existence D T N S' g' ∧ eventually_constant_family S' g')

def gl_main_implication : Prop :=
  ideal_geometry_conjectures.F.multivariate_polynomial_perturbation → prime_ideal_cardinality_bound_gluing_data_and_stability → finite_cover_decomposition_property → small_cover_decomposition_property → galois_equivariance_g2_g3 → refinement_with_imaginary_split → cm_invariants_algebraic → constant_diagonal_entries → loc_stability_existence → separation_existence_statement → ad_cubed_eq_ad → encoding_pullback_properties →
    encoding_local_membership → form_preservation_diophantine → no_encoding_contradiction → encoding_reduction_step → main_prop_definition_encoding_and_diophantine_reduction → encoding_degree_bound_transfer → concentration_implies_locality → gl_main_step_with_alternative

theorem gl_rank_bound_four_n {n : ℕ} (S : finite_set_sequence_pair n 0) (g : gl_poly_matrix n) : vanishing_on_large_subsets S g (4 * n) := by
  refine ⟨1, le_rfl, fun J left_kernel_of_one_minus_eps => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  have h2 : Fintype.card (holomorphic_function n) = n * (2 * 2) := by simp [holomorphic_function, Fintype.card_prod, Fintype.card_fin]
  omega

def gl_trivial_rank_zero : Prop := ∀ (n : ℕ) (S : finite_set_sequence_pair n 0) (g : gl_poly_matrix n), eventually_constant_family S g → vanishing_on_large_subsets S g 0

theorem gl_trivial_rank_zero_proof : gl_trivial_rank_zero := by
  intro n S g hc
  refine ⟨1, le_rfl, fun J left_kernel_of_one_minus_eps => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using left_kernel_of_one_minus_eps)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (gl_matrix_entry_extraction g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => gl_matrix_entry_extraction g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (gl_matrix_entry_extraction g₀ e) : MvPolynomial (holomorphic_function n) ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial (holomorphic_function n) ℂ).totalDegree
            (MvPolynomial.C (gl_matrix_entry_extraction g₀ e) : MvPolynomial (holomorphic_function n) ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def analytic_coordinate_subalgebra : Prop :=
  gl_main_step_with_alternative → ∀ (D : quaternion_structure) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n),
    spectral_decomposition_core T → diophantine_sieve_existence D T N S g → growth_param_conditions T S → False

def gl_final_implication : Prop :=
  ideal_geometry_conjectures.F.multivariate_polynomial_perturbation → prime_ideal_cardinality_bound_gluing_data_and_stability → finite_cover_decomposition_property → small_cover_decomposition_property → contradiction_implies_main_result → galois_equivariance_g2_g3 → refinement_with_imaginary_split → cm_invariants_algebraic → constant_diagonal_entries → loc_stability_existence → separation_existence_statement → ad_cubed_eq_ad →
    encoding_pullback_properties → encoding_local_membership → form_preservation_diophantine → no_encoding_contradiction → encoding_reduction_step → main_prop_definition_encoding_and_diophantine_reduction → encoding_degree_bound_transfer → concentration_implies_locality → gl_main_implication → analytic_coordinate_subalgebra → ideal_geometry_conjectures.main_counting_conjecture

theorem gl_final_implication_proof : ideal_geometry_conjectures.GL.gl_final_implication := by
  intro iterated_power_tower_bounded_height_finiteness integer_null_vector_existence_result pf pc st h_degree_bound_38 h_intro_var_58 h_aux_11 h_intro_114 n1 degree_triple eta2_over_eta3_cubed h_param_18 h_zeta_dependence analytic_zeta_polynomial_dependence_result zeta_dependence_2 h_extra_hypothesis_7 zeta_dependence h_extra_param_3 h_main_result_14 li choice_cp_log_q_bound
  exact st (choice_cp_log_q_bound (li iterated_power_tower_bounded_height_finiteness integer_null_vector_existence_result pf pc h_degree_bound_38 h_intro_var_58 h_aux_11 h_intro_114 n1 degree_triple eta2_over_eta3_cubed h_param_18 h_zeta_dependence analytic_zeta_polynomial_dependence_result zeta_dependence_2 h_extra_hypothesis_7 zeta_dependence h_extra_param_3 h_main_result_14))

end

end ideal_geometry_conjectures.GL
