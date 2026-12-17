module
public import Proofs.field_element_construction
public import Proofs.field_sieve_construction
public import Proofs.galois_valuation_product
public import Proofs.encoding_disagreement_bound
public import Proofs.zmod_approximation_lift
public import Proofs.galois_twisted_basis_map
public import Proofs.independence_construction
public import Proofs.independent_family_props
public import Proofs.coordinate_dependence_reindex
public import Proofs.event_probability_bounds
public import Proofs.outer_measure_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.encoding_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois

namespace bounded_pole_structure

theorem independent_family_composition {ι κ A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup A] [Fintype A] {E : saturation_set → ι → A} (hE : proper_analytic_action_data E) {f : κ → ι}
    (hf : Function.Injective f) : proper_analytic_action_data (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → A) →+ (κ → A) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  exact hE.comp (surjective_add_hom_is_measurable φ hφ)

theorem fintype_instance_independent {Γ : Type} {i₁ i₂ : Fintype Γ} {E : saturation_set → Γ} (h : @proper_analytic_action_data Γ i₁ E) : @proper_analytic_action_data Γ i₂ E := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact h

theorem constant_family_shift_maps_and_error_bounds {κ A : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ) (hk : ∀ k, k = k₀)
    [AddCommGroup A] [Fintype A] {X : saturation_set → A} (hX : proper_analytic_action_data X) : proper_analytic_action_data (fun o (_ : κ) => X o) := by
  let φ : A →+ (κ → A) := { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => ⟨y k₀, funext fun k => by
    show y k₀ = y k
    rw [← hk k]⟩
  exact hX.comp (surjective_add_hom_is_measurable φ hφ)

def shift_add_hom_def (n : ℕ) (quadratic_form_real_part_nonnegativity : 0 < n) (T A : Type) [CommRing A] (s : A) :
    ((Fin n × T) ⊕ T → A) →+ (Fin n × T → A) where
  toFun x p := if (p.1 : ℕ) = 0 then x (Sum.inr p.2) + s * x (Sum.inl (⟨0, quadratic_form_real_part_nonnegativity⟩, p.2))
    else x (Sum.inl (⟨(p.1 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.1.2⟩, p.2))
  map_zero' := by
    funext p
    simp
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> ring

theorem shift_map_at_zero_index {n : ℕ} (quadratic_form_real_part_nonnegativity : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (τ : T) : shift_add_hom_def n quadratic_form_real_part_nonnegativity T A s x (⟨0, quadratic_form_real_part_nonnegativity⟩, τ) = x (Sum.inr τ) + s * x (Sum.inl (⟨0, quadratic_form_real_part_nonnegativity⟩, τ)) := by
  simp [shift_add_hom_def]

theorem shift_map_at_nonzero_index {n : ℕ} (quadratic_form_real_part_nonnegativity : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (k : Fin n) (τ : T) (hk : (k : ℕ) ≠ 0) :
    shift_add_hom_def n quadratic_form_real_part_nonnegativity T A s x (k, τ) = x (Sum.inl (⟨(k : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩, τ)) := by
  simp [shift_add_hom_def, hk]

theorem shift_map_surjective (n : ℕ) (quadratic_form_real_part_nonnegativity : 0 < n) (T A : Type) [CommRing A] (s : A) :
    Function.Surjective (shift_add_hom_def n quadratic_form_real_part_nonnegativity T A s) := by
  intro y
  refine ⟨Sum.elim (fun q => if h : (q.1 : ℕ) + 1 < n then y (⟨(q.1 : ℕ) + 1, h⟩, q.2) else 0)
    (fun τ => y (⟨0, quadratic_form_real_part_nonnegativity⟩, τ) - s * (if h : 0 + 1 < n then y (⟨0 + 1, h⟩, τ) else 0)), funext fun p => ?_⟩
  obtain ⟨k, τ⟩ := p
  by_cases h0 : (k : ℕ) = 0
  · have hk : k = ⟨0, quadratic_form_real_part_nonnegativity⟩ := Fin.ext h0
    subst hk
    rw [shift_map_at_zero_index]
    simp
  · rw [shift_map_at_nonzero_index quadratic_form_real_part_nonnegativity s _ k τ h0]
    have h1 : (k : ℕ) - 1 + 1 < n := by omega
    simp only [Sum.elim_inl, Fin.val_mk, dif_pos h1]
    exact congrArg y (Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl)

theorem error_bound_with_two_terms {d N m B Q u N₀ τ : ℝ} (hd : 0 ≤ d) (hN : 3 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (q_diagonal_mul_b : Q ≤ B) (hBN : B ≤ N₀) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * m / N₀ + (d * (2 * N * m / B + N / u) + d / u) ≤ τ / 4 := by
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have h_poly_coeff_nonneg : 0 ≤ d * m / Q := by positivity
  have h_bound_57 : 0 ≤ d / u := by positivity
  have h_coeff_eq_15 : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have h2' : 8 * N * (d / u) ≤ τ := by
    rw [show 8 * N * (d / u) = 8 * N * d / u by ring]
    exact h2
  have e1 : d * m / N₀ ≤ d * m / Q :=
    div_le_div_of_nonneg_left (by positivity) hQ (q_diagonal_mul_b.trans hBN)
  have e2 : d * (2 * N * m / B) ≤ 2 * N * (d * m / Q) := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show 2 * N * (d * m / Q) = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ q_diagonal_mul_b
  have g_inverse_lipschitz : d * (N / u) = N * (d / u) := by ring
  have matrix_right_inverse := mul_nonneg (sub_nonneg.2 hN) h_poly_coeff_nonneg
  have matrix_left_inverse := mul_nonneg (sub_nonneg.2 hN) h_bound_57
  rw [mul_add, g_inverse_lipschitz]
  nlinarith

theorem error_bound_single_term {d N m Q M τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (le_maximal : Q ≤ M)
    (h1 : 4 * N * d * m / Q ≤ τ / 8) : d * m / M ≤ τ / 4 := by
  have h_poly_coeff_nonneg : 0 ≤ d * m / Q := by positivity
  have h_coeff_eq_15 : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have e1 : d * m / M ≤ d * m / Q := div_le_div_of_nonneg_left (by positivity) hQ le_maximal
  have matrix_right_inverse := mul_nonneg (sub_nonneg.2 hN) h_poly_coeff_nonneg
  nlinarith

theorem variable_upper_bound_from_ratio {d N x Q τ : ℝ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hx : 0 ≤ x) (hQ : 0 < Q) (hτ : τ ≤ 1)
    (h1 : 4 * N * d * x / Q ≤ τ / 8) : x ≤ Q := by
  have h_coeff_eq_15 : 4 * N * d * (x / Q) ≤ τ / 8 := by
    rw [show 4 * N * d * (x / Q) = 4 * N * d * x / Q by ring]
    exact h1
  have h_poly_coeff_nonneg : 0 ≤ x / Q := by positivity
  have h_det_nonzero : 1 ≤ N * d := by nlinarith
  have hle : x / Q ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 h_det_nonzero) h_poly_coeff_nonneg]
  rwa [div_le_one hQ] at hle

theorem tau_le_one (sc : sieve_parameter_context) : sc.τ ≤ 1 := by
  have hT : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.chain_edge_lengths_positive.le hT.le
  have h1 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one hT]
    have h2 : 1 / sc.T ≤ 1 := by
      rw [div_le_one hT]
      linarith [sc.sc_T_lower_bound]
    linarith [sc.degree_bound_under_map_over_morphism, sc.sc_T_lower_bound]
  exact sc.tau_le_bound_2.trans (pow_le_one₀ h0 h1)

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem g_le_b_zero : (G.has_sesquilinear_decomposition : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.field_val := G.h_valuation_bound_20
  have hq : (0 : ℝ) ≤ G.has_sesquilinear_decomposition := Nat.cast_nonneg _
  calc (G.has_sesquilinear_decomposition : ℝ) = 1 * 1 * G.has_sesquilinear_decomposition := by ring
    _ ≤ c ^ 4 * G.field_val * G.has_sesquilinear_decomposition := by gcongr
    _ ≤ G.B₀ := G.h_bound_ineq_2

theorem B0_leq_q0_pow_a_times_B0 (a : ℕ) : G.B₀ ≤ (G.q₀ : ℕ) ^ a * G.B₀ :=
  Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem X0_independence_and_locality (quadratic_form_real_part_nonnegativity : 0 < G.n) :
    proper_analytic_action_data (G.X 0) ∧ Indep (G.X 0) (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, quadratic_form_real_part_nonnegativity⟩} => G.X j ω), G.Z ω)) ∧
      Loc (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, quadratic_form_real_part_nonnegativity⟩} => G.X j ω), G.Z ω)) := by
  classical
  have hW := independent_family_measure.equiv_preserves_valid_config G.equiv_extension_preserves_injectivity ((Equiv.prodCongr (Equiv.piSplitAt (⟨0, quadratic_form_real_part_nonnegativity⟩ : Fin G.n)
    (fun k : Fin G.n => uniform_ball D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k : ℕ) - 1)) * G.B₀)))
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  obtain ⟨hX, -, hI⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := G.X 0) (E' := fun ω =>
    ((fun j : {j : Fin G.n // j ≠ ⟨0, quadratic_form_real_part_nonnegativity⟩} => G.X j ω),
      (G.Z ω, G.R ω, fun j : Fin G.N => (G.right_divisibility j ω, G.polynomial_closure j ω))))).1 hW
  have hf : measurable_wrt (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, quadratic_form_real_part_nonnegativity⟩} => G.X j ω), G.Z ω)) (fun ω =>
      ((fun j : {j : Fin G.n // j ≠ ⟨0, quadratic_form_real_part_nonnegativity⟩} => G.X j ω),
        (G.Z ω, G.R ω, fun j : Fin G.N => (G.right_divisibility j ω, G.polynomial_closure j ω)))) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.1) h
    exact Prod.ext h1 h2
  exact ⟨hX, hI.mono (fun _ _ h => h) hf, Loc.pair_relation_base hI.2.1 hf⟩

end bounded_pole_structure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_existence_of_encoding (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} (G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only) {c : ℕ} {g : Parameters}
    {p₀ : transcendental_witness L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (hF : G.parameter_constraints_modular_lift_approximations w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (quadratic_form_real_part_nonnegativity : 0 < G.n) :
    ∀ P ∈ sc.ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E (fun α : Fin G.n => G.tower_one_lower_bound α) := by
  classical
  intro P hP
  have hP' : P ∈ w.multiplicative_submultiplicative := hF.jacobian_u_bound_exp.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hQ : (0 : ℝ) < G.has_sesquilinear_decomposition := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have q_diagonal_mul_b := bounded_pole_structure.g_le_b_zero G
  have moller_column_decomposition : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    haveI := (w.ext_galois_basis 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hh : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.has_sesquilinear_decomposition : ℝ) ≤
      sc.τ / 8 := by
    rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
    exact hF.exists_good_approximation P hP
  have hN1 : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
  have h_m_ne_zero_2 : (P : ℕ) ^ sc.n ≤ G.has_sesquilinear_decomposition := by
    have h := bounded_pole_structure.variable_upper_bound_from_ratio moller_column_decomposition hN1 (Nat.cast_nonneg _) hQ (bounded_pole_structure.tau_le_one sc) hh
    exact_mod_cast h
  have bound_from_index : G.has_sesquilinear_decomposition ≤ G.B₀ := by exact_mod_cast q_diagonal_mul_b
  have hrd : ∀ x : 𝓞 L, w.gamma_existence_2 P sc.n x = w.ring_hom_map P hP' sc.n x := fun x => by
    simp only [main_construction_data_additive_combinatorics_sieve.gamma_existence_2, dif_pos hP']
    rfl
  rcases Nat.lt_or_ge G.n 2 with hn1 | hn2
  ·
    have eq_inv_right : (P : ℕ) ^ sc.n ≤ G.M 0 := h_m_ne_zero_2.trans (bound_from_index.trans (bounded_pole_structure.B0_leq_q0_pow_a_times_B0 G _))
    have h_bound_57 := G.m_k_valid_for_k_le_n (Nat.zero_le G.n)
    have hUc : proper_analytic_action_data fun o (_ : Fin G.n) => basis_repr_to_zmod (w.ext_galois_basis 1) (G.M 0) (G.tower_one_lower_bound 0 o) :=
      bounded_pole_structure.constant_family_shift_maps_and_error_bounds ⟨0, quadratic_form_real_part_nonnegativity⟩ (fun k => Fin.ext (by have := k.2; simp only [Fin.val_mk]; omega)) h_bound_57
    obtain ⟨E, trunc_error_bound_2, sorted_enumeration_tail⟩ := w.existence_of_modular_bound hP' sc.n (q := fun _ : Fin G.n => G.M 0) (G.M 0) eq_inv_right
      (fun _ => le_rfl) (fun _ o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.M 0) (G.tower_one_lower_bound 0 o)) hUc
    refine ⟨E, trunc_error_bound_2, fun α τ' => ?_⟩
    have hα : (α : ℕ) = 0 := by have := α.2; omega
    have boolean_component_weight : ∀ o, inv_apply_2 (w.ext_galois_basis 1) (basis_repr_to_zmod (w.ext_galois_basis 1) (G.M 0) (G.tower_one_lower_bound 0 o)) = G.tower_one_lower_bound α o := fun o => by
      rw [hα]
      exact congrFun (G.proj_k (Nat.zero_le G.n)) o
    have hM : (G.has_sesquilinear_decomposition : ℝ) ≤ (G.M 0 : ℕ) := by exact_mod_cast bound_from_index.trans (bounded_pole_structure.B0_leq_q0_pow_a_times_B0 G _)
    calc probability_x (fun o => E (α, τ') o ≠ w.gamma_existence_2 P sc.n (τ' • G.tower_one_lower_bound α o))
        = probability_x (fun o => E (α, τ') o ≠ w.gamma_existence_2 P sc.n (τ' • inv_apply_2 (w.ext_galois_basis 1) (basis_repr_to_zmod (w.ext_galois_basis 1) (G.M 0) (G.tower_one_lower_bound 0 o)))) :=
          congrArg probability_x (funext fun o => by rw [boolean_component_weight o])
      _ ≤ _ := sorted_enumeration_tail α τ'
      _ ≤ sc.τ / 4 := bounded_pole_structure.error_bound_single_term (by positivity) hN1 (by positivity) hQ hM hh
  ·
    obtain ⟨ρ, hρ⟩ : ∃ ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ sc.n), ρ = w.ring_hom_map P hP' sc.n := ⟨_, rfl⟩
    have finrank_le_d : ∀ x : 𝓞 L, w.gamma_existence_2 P sc.n x = ρ x := fun x => by rw [hρ]; exact hrd x
    obtain ⟨E₀, h_disjoint_surj_3, hpr⟩ := G.exists_encoding_low_disagreement (Nat.zero_le G.n) ((P : ℕ) ^ sc.n)
    have hU := bounded_pole_structure.independent_family_composition h_disjoint_surj_3 (Fin.succ_injective G.n)
    have almost_every := twisted_surjectivity_on_galois_pairs (w.good_func_indep P hP') ρ (w.ext_galois_basis 1) hU
    obtain ⟨hX, hXZ, one_point_weighted_sum_probabilistic_independence_bounds⟩ := bounded_pole_structure.X0_independence_and_locality G quadratic_form_real_part_nonnegativity
    have h_cast_left : (P : ℕ) ^ sc.n ≤ (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ :=
      h_m_ne_zero_2.trans (bound_from_index.trans (bounded_pole_structure.B0_leq_q0_pow_a_times_B0 G _))
    have ht : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L), measurable_wrt (fun ω => twist_ring_homomorphism ρ β.2 (G.tower_one_lower_bound ((β.1 : ℕ) + 1) ω))
        (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, quadratic_form_real_part_nonnegativity⟩} => G.X j ω), G.Z ω)) := by
      intro β ω ω' h
      have hX1 := congrArg Prod.fst h
      have jac_det_field := congrArg Prod.snd h
      have hb := G.k_is_admissible (k := (β.1 : ℕ) + 1) (by have := β.1.2; omega)
      have hb' := hb ω ω' (Prod.ext (funext fun j => congrFun hX1 ⟨j.1, fun he => by
        have h1 := j.2
        have h2 := congrArg Fin.val he
        simp only [Fin.val_mk] at h2
        omega⟩) jac_det_field)
      exact congrArg (twist_ring_homomorphism ρ β.2) hb'
    obtain ⟨E', proper_analytic_data_6, ext_indep_prop, h_eval_eq_5⟩ := extended_independence_construction one_point_weighted_sum_probabilistic_independence_bounds h_cast_left (w.ext_galois_basis 1) (twist_ring_homomorphism ρ)
      (twisted_basis_map_bijective (w.good_func_indep P hP') ρ (w.ext_galois_basis 1)) hX hXZ ht
      (E := fun β o => basis_evaluation_map (w.ext_galois_basis 1) (twist_ring_homomorphism ρ) (E₀ o β.1.succ) β.2) (by convert almost_every)
    have h_gal_action : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L),
        probability_x (fun o => E' (Sum.inl β) o ≠ twist_ring_homomorphism ρ β.2 (G.tower_one_lower_bound ((β.1 : ℕ) + 1) o)) ≤
          (Fintype.card w.D : ℝ) * (2 * ((G.n : ℝ) + 1) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / G.B₀ +
            ((G.n : ℝ) + 1) / G.u) := by
      intro β
      refine le_trans (ext_indep_prop β) (le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun o ho =>
        ⟨β.1.succ, by simp, fun heq => ho ?_⟩) hpr)
      show basis_evaluation_map (w.ext_galois_basis 1) (twist_ring_homomorphism ρ) (E₀ o β.1.succ) β.2 = twist_ring_homomorphism ρ β.2 (G.tower_one_lower_bound ((β.1 : ℕ) + 1) o)
      rw [heq, basis_map_eval_simp]
      simp [field_data_structure_field_valuation_galois.conditional_generator]
    have h_scaled_bound_9 : (3 : ℝ) ≤ (G.n : ℝ) + 1 := by
      have : (2 : ℝ) ≤ G.n := by exact_mod_cast hn2
      linarith
    have hBN : (G.B₀ : ℝ) ≤ (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by
      exact_mod_cast bounded_pole_structure.B0_leq_q0_pow_a_times_B0 G _
    have htop := bounded_pole_structure.error_bound_with_two_terms (by positivity) h_scaled_bound_9 (by positivity) hQ hu q_diagonal_mul_b hBN hh hF.cubic_bound_inequality_2
    refine ⟨fun p o => bounded_pole_structure.shift_add_hom_def G.n quadratic_form_real_part_nonnegativity (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
      (fun i => E' i o) p, ?_, fun α τ' => ?_⟩
    · refine bounded_pole_structure.fintype_instance_independent (proper_analytic_data_6.comp (surjective_add_hom_is_measurable _
        (bounded_pole_structure.shift_map_surjective G.n quadratic_form_real_part_nonnegativity (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n)))))
    · have h_poly_coeff_nonneg : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) /
          (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by positivity
      have h_bound_57 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
      by_cases h0 : (α : ℕ) = 0
      · have hα : α = ⟨0, quadratic_form_real_part_nonnegativity⟩ := Fin.ext h0
        subst hα
        refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 (B := fun o =>
          E' (Sum.inr τ') o ≠ twist_ring_homomorphism ρ τ' (inv_apply_2 (w.ext_galois_basis 1) (G.X 0 o)) ∨
            (E' (Sum.inl (⟨0, quadratic_form_real_part_nonnegativity⟩, τ')) o ≠ twist_ring_homomorphism ρ τ' (G.tower_one_lower_bound (0 + 1) o) ∨
              G.tower_one_lower_bound 0 o ≠ inv_apply_2 (w.ext_galois_basis 1) (G.X 0 o) + (G.s : 𝓞 L) * G.tower_one_lower_bound (0 + 1) o)) fun o ho => ?_)
          ((entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.outer_measure_subadditive_zmod_encode_decode
            (le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun o h => ⟨τ', h⟩) h_eval_eq_5)
            (entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.outer_measure_subadditive_zmod_encode_decode (h_gal_action (⟨0, quadratic_form_real_part_nonnegativity⟩, τ')) (G.recurrence_measure_small quadratic_form_real_part_nonnegativity))).trans htop)
        by_contra hno
        push_neg at hno
        obtain ⟨h1, h2, h3⟩ := hno
        apply ho
        show bounded_pole_structure.shift_add_hom_def G.n quadratic_form_real_part_nonnegativity (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (⟨0, quadratic_form_real_part_nonnegativity⟩, τ') = w.gamma_existence_2 P sc.n (τ' • G.tower_one_lower_bound 0 o)
        rw [bounded_pole_structure.shift_map_at_zero_index, h1, h2, finrank_le_d, h3, ← twist_ring_homomorphism_eval]
        simp only [map_add, map_mul, map_natCast]
      · have from_membership : (α : ℕ) - 1 < G.n := lt_of_le_of_lt (Nat.sub_le _ _) α.2
        refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 (B := fun o =>
          E' (Sum.inl (⟨(α : ℕ) - 1, from_membership⟩, τ')) o ≠
            twist_ring_homomorphism ρ τ' (G.tower_one_lower_bound (((⟨(α : ℕ) - 1, from_membership⟩ : Fin G.n) : ℕ) + 1) o)) fun o ho kernel_nonzero => ho ?_)
          ((h_gal_action (⟨(α : ℕ) - 1, from_membership⟩, τ')).trans (by linarith))
        show bounded_pole_structure.shift_add_hom_def G.n quadratic_form_real_part_nonnegativity (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (α, τ') = w.gamma_existence_2 P sc.n (τ' • G.tower_one_lower_bound α o)
        rw [bounded_pole_structure.shift_map_at_nonzero_index quadratic_form_real_part_nonnegativity _ _ α τ' h0, kernel_nonzero, finrank_le_d, twist_ring_homomorphism_eval]
        have hs : (α : ℕ) - 1 + 1 = α := by omega
        simp only [Fin.val_mk, hs]

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.encoding_existence
