import Proofs.witt_vector_filtration_4
import Proofs.filtration_valuation_bounds
import Proofs.valuation_submodule_bound
import Proofs.filtration_vanishing_coeff
import Proofs.witt_vector_norm_bounds_2
import Proofs.witt_vector_norm_balls
import Proofs.witt_vector_filtration_approx

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

namespace witt_polynomial_evaluation

variable {p : ℕ} {K : Type} [Field K]

theorem ev_witt_map_commutes [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : tree_lift_data p ι S) (Q : computable_with_exp_bound K dep) :
    ev K dep (tree_lift_data.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [tree_lift_data.map, WittVector.map_coeff]

theorem ev_congr_of_coeff_eq {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : tree_lift_data p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem witt_poly_truncation_well_defined [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : tree_lift_data p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (witt_vector_eval_hom p K z P) = WittVector.truncate n (witt_vector_eval_hom p K z' P) := by
  unfold witt_vector_eval_hom
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem witt_poly_map_commute [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : tree_lift_data p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (witt_vector_eval_hom p K z P) = witt_vector_eval_hom p K (tree_lift_data.map f.toRingHom z) P := by
  unfold witt_vector_eval_hom
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem ev_coeff_at_X {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : tree_lift_data p ι S) (v : tree_node_tree_pullback_submodule dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem truncate_n_map_ghostComp_eq [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : tree_lift_data p ι S) (l : ι) :
    WittVector.truncate n
        (tree_lift_data.map (ev K (fun _ : ι => n) z).toRingHom (teichm_ller_lift p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, tree_lift_data.map, WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk, j.2,
    dite_true]
  exact ev_coeff_at_X _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def denominator_coeff_zero : witt_mv_polynomial K n α := (witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : α => n) K) den).coeff 0

abbrev away_ring_witt_polynomial_evaluation : Type := Localization.Away (denominator_coeff_zero p K n den)

def numerator_witt_in_away : tree_lift_data p α (away_ring_witt_polynomial_evaluation p K n den) :=
  tree_lift_data.map (IsScalarTower.toAlgHom K (witt_mv_polynomial K n α) (away_ring_witt_polynomial_evaluation p K n den)).toRingHom
    (teichm_ller_lift p (fun _ : α => n) K)

theorem coeff_zero_algebraMap_eq :
    (witt_vector_eval_hom p K (numerator_witt_in_away p K n den) den).coeff 0 =
      algebraMap _ (away_ring_witt_polynomial_evaluation p K n den) (denominator_coeff_zero p K n den) := by
  rw [numerator_witt_in_away, ← witt_poly_map_commute, WittVector.map_coeff]
  rfl

def unit_in_away_ring [CharP (away_ring_witt_polynomial_evaluation p K n den) p] : (WittVector p (away_ring_witt_polynomial_evaluation p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (denominator_coeff_zero p K n den)).unit)
    (A := witt_vector_eval_hom p K (numerator_witt_in_away p K n den) den) (by
      rw [coeff_zero_algebraMap_eq, IsUnit.unit_spec])

def num_witt_extended [CharP (away_ring_witt_polynomial_evaluation p K n den) p] : tree_lift_data p (α ⊕ β) (away_ring_witt_polynomial_evaluation p K n den) :=
  Sum.elim (numerator_witt_in_away p K n den) fun l =>
    ↑(unit_in_away_ring p K n den)⁻¹ * witt_vector_eval_hom p K (numerator_witt_in_away p K n den) (num l)

theorem ev_coeff_zero (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : tree_lift_data p α S) :
    ev K (fun _ : α => n) x (denominator_coeff_zero p K n den) = (witt_vector_eval_hom p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (witt_poly_truncation_well_defined n _ x (truncate_n_map_ghostComp_eq (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← witt_poly_map_commute, WittVector.map_coeff]
  rfl

def lift_to_away_ring (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : tree_lift_data p α S)
    (h : IsUnit ((witt_vector_eval_hom p K x den).coeff 0)) : away_ring_witt_polynomial_evaluation p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (denominator_coeff_zero p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, ev_coeff_zero p K n den hn]
    exact h.pow k)

theorem lift_agrees_on_algebraMap (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : tree_lift_data p α S)
    (h : IsUnit ((witt_vector_eval_hom p K x den).coeff 0)) (r : witt_mv_polynomial K n α) :
    lift_to_away_ring p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [lift_to_away_ring, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem ev_decompose_via_lift [CharP (away_ring_witt_polynomial_evaluation p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : tree_lift_data p (α ⊕ β) S) (h : IsUnit ((witt_vector_eval_hom p K (x ∘ .inl) den).coeff 0))
    (h_aeval_eq_zero : ∀ l, witt_vector_eval_hom p K (x ∘ .inl) den * x (.inr l) = witt_vector_eval_hom p K (x ∘ .inl) (num l))
    (A : witt_mv_polynomial K n (α ⊕ β)) :
    ev K _ x A = lift_to_away_ring p K n den hn (x ∘ .inl) h (ev K _ (num_witt_extended p K n den num) A) := by
  set ψ := lift_to_away_ring p K n den hn (x ∘ .inl) h
  have h_generic : ∀ a, WittVector.truncate n (tree_lift_data.map ψ.toRingHom (numerator_witt_in_away p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : tree_lift_data.map ψ.toRingHom (numerator_witt_in_away p K n den) a =
        tree_lift_data.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (teichm_ller_lift p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [tree_lift_data.map, numerator_witt_in_away, WittVector.map_coeff]
      exact lift_agrees_on_algebraMap p K n den hn _ h _
    rw [e, truncate_n_map_ghostComp_eq]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (witt_vector_eval_hom p K (numerator_witt_in_away p K n den) P)) =
      WittVector.truncate n (witt_vector_eval_hom p K (x ∘ .inl) P) := fun P => by
    rw [witt_poly_map_commute]
    exact witt_poly_truncation_well_defined n _ _ h_generic P
  have key : ∀ l, WittVector.truncate n (tree_lift_data.map ψ.toRingHom (num_witt_extended p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact h_generic a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(unit_in_away_ring p K n den)⁻¹) *
          WittVector.truncate n (witt_vector_eval_hom p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(unit_in_away_ring p K n den) : WittVector p (away_ring_witt_polynomial_evaluation p K n den)) =
            witt_vector_eval_hom p K (numerator_witt_in_away p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : tree_lift_data.map ψ.toRingHom (num_witt_extended p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(unit_in_away_ring p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (witt_vector_eval_hom p K (numerator_witt_in_away p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← h_aeval_eq_zero l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← ev_witt_map_commutes, ev_congr_of_coeff_eq n x (tree_lift_data.map ψ.toRingHom (num_witt_extended p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem evaluation_vanishing_implies_witt_condition_instance : poly_eval_specialization := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 h_aeval_eq_zero hA
  have hu : IsUnit ((witt_vector_eval_hom p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (away_ring_witt_polynomial_evaluation p K n den) :=
    (lift_to_away_ring p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (away_ring_witt_polynomial_evaluation p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have house_zero_eq_zero_house_function_and_theta_polynomials : ev K _ (num_witt_extended p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (denominator_coeff_zero p K n den))
      (ev K _ (num_witt_extended p K n den num) A)
    have h1 := congrArg (lift_to_away_ring p K n den hn _ hu) hrm
    rw [map_mul, ← ev_decompose_via_lift p K n den num hn x hu h_aeval_eq_zero A, hA, zero_mul, lift_agrees_on_algebraMap] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' k_nonneg_2 aeval_vanishes
  rw [ev_decompose_via_lift p K n den num hn x' (isUnit_iff_ne_zero.mpr k_nonneg_2) aeval_vanishes A, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]

end witt_polynomial_evaluation

open witt_polynomial_evaluation in
theorem witt_filtration_implies_evaluation_vanishing : witt_polynomial_evaluation := fun _ => evaluation_vanishing_implies_witt_condition_instance

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private theorem witt_vector_frobenius_coefficient {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : tree_lift_data p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (denominator_power_element p K n (β := β) den) =
      (witt_vector_eval_hom p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [denominator_power_element, map_pow]
  congr 1
  have key : ∀ W : WittVector p (witt_mv_polynomial K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (witt_mv_polynomial K n (α ⊕ β)))) (fun a => teichm_ller_lift p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, teichm_ller_lift, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _

theorem vanishing_implies_degree_bound_transfer : weight_filtration_arithmetic_bounds := by
  intro iterated_exp_properties_hold witt_structural_valuation_property lift_poly_with_tau_coefficients N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ filtered_chain x hx h_forall_b_y
  by_cases h0 : denominator_power_element p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (β := β) den = 0
  · have h := congrArg (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [witt_vector_frobenius_coefficient hn, map_zero] at h
    have hw : witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [witt_vector_eval_hom, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, pullback_pos_def_instance, house_one_le_one_house_function_and_theta_polynomials, total_coeff_degree, h_homogeneous_in_set⟩ :=
    (iterated_exp_properties_hold p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : weight_filtration_arithmetic_bounds.matrix_step_function_data_structure p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, n_positive := hn, derivation_recursive_formula := hc, c_cube_le_k := hk',
      den_total_degree_le_n := hden, num_le := hnum, h_degree_bound_15 := hρ, tau_bounds := hτ, den_pow_ne_zero := h0, T := T,
      torus_le_image_under_local_hom := pullback_pos_def_instance, T_one := by rw [house_one_le_one_house_function_and_theta_polynomials, mul_one],
      T_degree_bound := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using total_coeff_degree ω t₀ δ A ht₀ hω hA,
      witt_vanishing_implies := fun b A hb hA hV => by simpa [perturbed_point, evaluation_submodule_bounded_height_framework] using h_homogeneous_in_set b A hb hA hV,
      main_theorem_statement_3 := (iterated_exp_properties_hold p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n).2.2.2.1, witt_structural_valuation_property := witt_structural_valuation_property, lift_poly_with_tau_coefficients := lift_poly_with_tau_coefficients }
  obtain ⟨𝒞, h𝒞⟩ := D.existence_of_filtered_submodule_chain filtered_chain
  have valuation_bound : ∀ a ≤ D.len, D.submodule_weight_bounds 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.chain_of_submodules_trivial 𝒞 h𝒞
    | succ a ih => exact fun ha => D.inductive_step_witt_vector_filtration_main 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.main_vanishing_coefficient_zero 𝒞 h𝒞 (valuation_bound _ le_rfl) x hx h_forall_b_y

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V bounded_height_framework.height_bound_implications.shift_invariance_bounds
open bounded_height_framework.V.number_field_p_adic_transfer (specialize unit_criterion_prop independent_pair_structure non_indep_bounded_is_small)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open Fintype (card)
open bounded_height_framework.algebraic_number_theory_minkowski

namespace implication_multi_family_bound

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  {n : ℕ}

private theorem witt_vector_norm_subadditivity (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (x : η → WittVector p S) (a b : ℝ) :
    auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n x a * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n x b ≤ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n x (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hL p K n η S x).2.2.1 a b _ _ hy hz

private theorem submodule_mul_ideal_containment (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (x : η → WittVector p S)
    (M : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : M ≤ M * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n x a := fun m hm => by
  simpa using Submodule.mul_mem_mul hm ((hL p K n η S x).1 ha (hL p K n η S x).2.1)

omit [CharP K p] in
private theorem witt_vector_approx_monotone {κ : Type} (r : κ → WittVector p S) {k k' : ℕ} (h : k ≤ k') :
    eigenform_submodule_witt_vector_valuation_filtration_3 p K n k r ≤ eigenform_submodule_witt_vector_valuation_filtration_3 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ =>
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans (by exact_mod_cast h))

private theorem polynomial_bound_by_power_witt_vector_norm_submodule_containment {g k : ℕ} (hk : k ≤ g) :
    (g + 2) ^ 8 * k + (g + 2) ^ 8 * k + (g + 2) ^ 12 ≤ (g + 2) ^ 20 := by
  have h1 : (g + 2) ^ 8 * k ≤ (g + 2) ^ 12 :=
    calc (g + 2) ^ 8 * k ≤ (g + 2) ^ 8 * (g + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (g + 2) ^ 9 := (pow_succ _ _).symm
      _ ≤ (g + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 20 :=
    calc 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 8 * (g + 2) ^ 12 :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 8))
      _ = (g + 2) ^ 20 := by rw [← pow_add]
  linarith

end implication_multi_family_bound

open implication_multi_family_bound in
theorem main_namespace_alias_witt_vector_valuation_filtration_3 : implication_multi_family_bound := by
  intro hL option_ext_witt_vector γ ι ζ φ μ κ _ _ _ _ _ _ 𝒜 n k len g flat_case_split den cof num ρ' hn hP hg hsize hb h_one_le_rho p _
    c' c hc hchain τ s s' hτ k' hk' S _ _ x E hE hnum 𝒪 𝓡
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  obtain ⟨t, analytic_functions_and_graded_rings, u, hX, h_one_le_pow_3, hu, ht, h_obtain_component, hus, hDs, h_graded_ring_cond, -, h_witt_vector⟩ :=
    main_specialization_theorem_witt_vector_valuation_filtration_3 hL 𝒜 n k g den cof num hn hP hg hsize hb p c' c hc S (x ∘ .inl) E hE
  obtain ⟨𝒞, h0, reduce_polynomial_identity_to_S, hlast⟩ := hchain S t analytic_functions_and_graded_rings h_one_le_pow_3
  let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c a)
  let J := auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y
  let witt_submodule := auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (fun o : Option ι => o.elim analytic_functions_and_graded_rings t) k
  let eval_submodule_witt := eigenform_submodule_witt_vector_valuation_filtration_3 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k fun i => eval_split_vars_hom cS t (𝒜.ρ i)
  obtain ⟨hmono, -, -, -, -, -, -, hsub⟩ := hL p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n _ S y
  have h_k_le_g : k ≤ g := by omega
  have h_pow_bound_3 : (g + 2) ^ 20 ≤ k' := hk'
  have hsum := polynomial_bound_by_power_witt_vector_norm_submodule_containment h_k_le_g
  have hA : (g + 2) ^ 8 * k + (g + 2) ^ 8 * k ≤ k' :=
    (Nat.le_add_right _ _).trans (hsum.trans h_pow_bound_3)
  have h_linear_bound : g ≤ k' := (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num) _).trans h_pow_bound_3)
  have hO : witt_submodule ≤ J (((g + 2) ^ 8 * k : ℕ) : ℝ) := by
    have := hsub (Option ι) (fun o => o.elim analytic_functions_and_graded_rings t) ((g + 2) ^ 8) k fun o => by
      cases o; exacts [h_obtain_component, ht _]
    simpa using this
  have hρ : ∀ i, eval_split_vars_hom cS t (𝒜.ρ i) = witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (x ∘ .inl) (specialize c' (ρ' i)) * u := by
    intro i
    rw [number_field_p_adic_transfer.witt_vector_ghost_component_ball_bounds.specialize_eq_map_eval, h_one_le_rho (WittVector p S)
      (fun a => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' a)) (x ∘ .inl) cS t
      (fun a => by rw [hc a, map_mul]) hX i]
    linear_combination (-eval_split_vars_hom cS t (𝒜.ρ i)) * hu
  have hR : eval_submodule_witt ≤ 𝓡 * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
    (congrArg (fun r => eigenform_submodule_witt_vector_valuation_filtration_3 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r) (funext hρ)).le.trans
      ((weight_bound_product hL _ _ u hus k).trans (mul_le_mul' (witt_vector_approx_monotone _ (h_k_le_g.trans h_linear_bound)) le_rfl))
  have hc0 : (0 : ℝ) ≤ (((g + 2) ^ 8 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ C : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S, (C ⊔ eval_submodule_witt) * witt_submodule ≤
      (C ⊔ 𝓡) * J ((((g + 2) ^ 8 * k : ℕ) : ℝ) + (((g + 2) ^ 8 * k : ℕ) : ℝ)) := fun C =>
    calc (C ⊔ eval_submodule_witt) * witt_submodule
        ≤ (C ⊔ 𝓡) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
          mul_le_mul' (sup_le ((submodule_mul_ideal_containment hL _ C hc0).trans (mul_le_mul' le_sup_left le_rfl))
            (hR.trans (mul_le_mul' le_sup_right le_rfl))) hO
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (witt_vector_norm_subadditivity hL _ _ _)
  have decay_bounds : ∀ C : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S,
      (C ⊔ eval_submodule_witt) * witt_submodule * J (((g + 2) ^ 12 : ℕ) : ℝ) ≤ (C ⊔ 𝓡) * 𝒪 := by
    intro C
    refine (mul_le_mul' (key C) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((witt_vector_norm_subadditivity hL _ _ _).trans (hmono ?_))
    exact_mod_cast hsum.trans h_pow_bound_3
  refine ⟨𝒞, h0, fun a ha => ⟨(reduce_polynomial_identity_to_S a ha).1.trans (hO.trans (hmono ?_)), fun q hq => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans hA
  · obtain ⟨P, R, symplectic_period_result, h_degree_bound_6, h_intro_var_25, neg_j_tau_product, hPR⟩ := main_approximation_theorem_witt_vector_valuation_filtration_3_3 option_ext_witt_vector 𝒜 n k g den cof num hn hP hg
      hb p c' c hc τ s s' hτ k' h_pow_bound_3 S x E hE hnum t analytic_functions_and_graded_rings hX h_one_le_pow_3 hDs h_witt_vector (flat_case_split a) q
      ((𝒞 a ⊔ eval_submodule_witt) * witt_submodule) fun f => (reduce_polynomial_identity_to_S a ha).2 f hq
    exact ⟨P, R, symplectic_period_result, h_degree_bound_6, h_intro_var_25, sup_le_sup_left (decay_bounds _) _ neg_j_tau_product, decay_bounds _ hPR⟩
  · refine ((key _).trans (mul_le_mul' le_rfl (hmono ?_))) hlast
    exact_mod_cast hA

end bounded_height_framework.witt_vector_valuation_filtration

end
