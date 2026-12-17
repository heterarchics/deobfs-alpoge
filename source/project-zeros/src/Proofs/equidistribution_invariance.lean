module

public import Proofs.sieve_weight_construction
public import Proofs.bounded_coefficient_cond
public import Proofs.truncation_sum_preservation
public import Proofs.approx_rational_point
public import Proofs.galois_valuation_combining
public import Proofs.crt_gauss_sum_decompose
public import Proofs.cone_evaluation_bounds_3
public import Proofs.shifted_weight_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace equidistribution_independence_galois_twist

theorem indep_equiv_map {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} (hE : uniform_random_variable E) (e : Γ ≃ Δ) :
    uniform_random_variable fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem existence_of_independent_complement_mod_m {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ k, NeZero (q k)]
    {X : (k : ι) → product_finite_type → ZMod (q k)} (hX : uniform_random_variable fun o k => X k o) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hXZ : Indep (fun o k => X k o) Z) {m : ℕ} [NeZero m] (hm : ∀ k, m ≤ q k) :
    ∃ E : ι → product_finite_type → ZMod m, uniform_random_variable (fun o k => E k o) ∧
      Indep (fun o => ((fun k => X k o), (fun k => E k o))) Z ∧
      ∀ k, probability_x (fun o => E k o ≠ slice_by_fixed_q m (lift_vec_to_O (X k)) o) ≤ (m : ℝ) / q k := by
  obtain ⟨E, Q, h_adjoin_le_q, hind, hpr⟩ := additive_combinatorics_sieve.field_ext_pigeonhole_decoding hX one_point_weighted_sum_probabilistic_independence_bounds hXZ hm
  refine ⟨E, pair_uniformity_implies_first_component h_adjoin_le_q, hind.mono (fun o o' h => ?_) (fun _ _ h => h),
    fun k => measure_bound_transfer_via_modular_lift (Q := fun o => ((Q k o : ℕ))) (hpr k)⟩
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1⟩

open Classical in
theorem existence_of_decomposing_map (w : main_construction_data_additive_combinatorics_sieve L) {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative)
    (n : ℕ) {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (hX : uniform_random_variable fun o α => X α o) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.twisted_module_map 1 (X α)) ∧
      Indep (fun o => ((fun α => X α o), (fun i => E i o))) Z := by
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let mod_p_ring_hom : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (mod_p_ring_hom k) := fun k => inferInstanceAs (NeZero (q k.1))
  let continuous_x : (k : ν × w.D) → product_finite_type → ZMod (mod_p_ring_hom k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → vec_mod_q w.D (q α)) ≃ ((k : ν × w.D) → ZMod (mod_p_ring_hom k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_analytic_at_2 : uniform_random_variable fun o k => continuous_x k o := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hX e
  have h_indep_23 : Indep (fun o k => continuous_x k o) Z :=
    hXZ.mono (fun o o' h => by funext k; exact congrFun (congrFun h k.1) k.2) fun _ _ h => h
  obtain ⟨mu_transform, trunc_error_bound, h_eisenstein_data, h_trunc_error_bound⟩ := existence_of_independent_complement_mod_m (q := mod_p_ring_hom) (X := continuous_x) h_analytic_at_2 one_point_weighted_sum_probabilistic_independence_bounds h_indep_23 (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → vec_mod_q w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : product_finite_type → ν → vec_mod_q w.D m := fun o => e' fun k => mu_transform k o
  have hY : uniform_random_variable Y := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map trunc_error_bound e'
  let poly_ring : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (basis_evaluation_map (w.basis_poly_term 1) poly_ring) := w.bijectivity_of_composed_map hP n
  refine ⟨fun i o => basis_evaluation_map (w.basis_poly_term 1) poly_ring (Y o i.1) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert bijective_basis_map_preserves_surjectivity (w.basis_poly_term 1) poly_ring hb hY
  · have hrd : ∀ a, w.sieve_map_definition P n a = w.ring_hom_map P hP n a := fun a => by rw [main_construction_data_additive_combinatorics_sieve.sieve_map_definition, dif_pos hP]; rfl
    have hsub : ∀ o, basis_evaluation_map (w.basis_poly_term 1) poly_ring (Y o α) τ' ≠ w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (X α) o) →
        ∃ j : w.D, mu_transform (α, j) o ≠ slice_by_fixed_q m (entropy_decomposition_determinant.probabilistic_independence_bounds.lift_vec_to_O (continuous_x (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have y_in_orbit : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [y_in_orbit, hrd]
      simp only [basis_evaluation_map, poly_ring, main_construction_data_additive_combinatorics_sieve.twisted_module_map, additive_combinatorics_sieve.Field.lift_vec_to_O, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc probability_x (fun o => basis_evaluation_map (w.basis_poly_term 1) poly_ring (Y o α) τ' ≠ w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (X α) o))
        ≤ probability_x (fun o => ∃ j : w.D, mu_transform (α, j) o ≠ slice_by_fixed_q m (entropy_decomposition_determinant.probabilistic_independence_bounds.lift_vec_to_O (continuous_x (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, probability_x (fun o => mu_transform (α, j) o ≠ slice_by_fixed_q m (entropy_decomposition_determinant.probabilistic_independence_bounds.lift_vec_to_O (continuous_x (α, j))) o) :=
          outer_measure_subadditivity.outer_measure_subadditivity_2 _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (h_trunc_error_bound (α, j)).trans ?_
          have h_log_height_nonneg_2 : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h_log_height_nonneg_2 (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · refine h_eisenstein_data.mono (fun o o' h => ?_) fun _ _ h => h
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨funext fun α => funext fun j => congrFun h.1 (α, j), funext fun i => ?_⟩
    show basis_evaluation_map (w.basis_poly_term 1) poly_ring (e' (fun k => mu_transform k o) i.1) i.2 = basis_evaluation_map (w.basis_poly_term 1) poly_ring (e' (fun k => mu_transform k o') i.1) i.2
    rw [h.2]

theorem equidistribution_reindexing_invariance {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} {V : ι → product_finite_type → 𝓞 L}
    (h : w.chain_and_tails_property ω S n a V) (eq : ι ≃ κ) : w.chain_and_tails_property ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) := by
  obtain ⟨hl, hc, hP⟩ := h
  refine ⟨fun k => hl _, ?_, fun P hP' => ?_⟩
  · rw [← Fintype.card_congr eq]; exact hc
  · obtain ⟨h1, h2, h3, E, hE⟩ := hP P hP'
    exact ⟨fun k => h1 _, fun k m μ => h2 _ m μ, h3, fun k => E (eq.symm k),
      uniform_random_variable.equiv_reindex hE.1 eq.symm.injective, fun k => hE.2 _⟩

theorem modulus_lower_bound_from_equidistribution {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {q : ι → ℕ} (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q γ := fun γ P hP => by
  have hf := (hq γ).2 P hP
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
  have h_find_spec := pow_pos hP0 n
  have h_pow_le_pow_48 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by nlinarith
  have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((q γ : ℕ) : ℝ) := by push_cast; exact h4.trans hf
  exact_mod_cast h5

end equidistribution_independence_galois_twist

open Classical in
theorem uniform_distribution_property.swap {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ}
    (hs : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    (h : uniform_distribution_property w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    uniform_distribution_property w ω S n (fun P i => Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1)
      (Sum.elim q' q) B e := by
  intro X hX
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ' ⊕ σ) := fun a b => Classical.propDecidable (a = b)
  let swap_flag : ((γ : σ' ⊕ σ) → vec_mod_q w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → vec_mod_q w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → product_finite_type → vec_mod_q w.D (Sum.elim q q' γ) := fun γ o => swap_flag (fun δ => X δ o) γ
  have hY : uniform_random_variable fun o γ => Y γ o := equidistribution_independence_galois_twist.indep_equiv_map hX swap_flag
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ' ⊕ σ) × (L ≃ₐ[ℚ] L) :=
    Equiv.prodCongr (Equiv.sumComm σ σ') (Equiv.refl _)
  have h1 := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.equiv_reindex hs (h Y hY) eq
  have e1 : (fun P (i : (σ' ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1) =
      fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
        Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  have e2 : scaled_pair_of_spectral_projections w X = scaled_pair_of_spectral_projections w Y ∘ eq.symm := by
    funext i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  rw [e1, e2]; exact h1

open Classical in
theorem uniform_distribution_property.drop {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ} {σ σ' : Type}
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n (Sum.elim q q'))
    (h_det_norm_lower_bound : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ)
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : uniform_distribution_property w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    uniform_distribution_property w ω S n a q (B + S ^ 30) (e + 1 / S) := by
  intro X hX
  let _ : DecidableEq σ := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq σ' := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨Y, hY, hYX⟩ := exists_independent_rename ((α : σ') → vec_mod_q w.D (q' α)) hX.1
  let Y' : (α : σ') → product_finite_type → vec_mod_q w.D (q' α) := fun α o => Y o α
  let witt_vec_fn : (γ : σ ⊕ σ') → product_finite_type → vec_mod_q w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => product_finite_type → vec_mod_q w.D (Sum.elim q q' γ)) (fun α => X α) (fun α => Y' α) γ
  have hX2 : uniform_random_variable fun o α => X α o := by convert hX
  have hU : uniform_random_variable fun o γ => witt_vec_fn γ o := by
    have := independent_family_measure.indep_equiv_map (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX2, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => vec_mod_q w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have h_pow_bound_8 : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := equidistribution_independence_galois_twist.modulus_lower_bound_from_equidistribution hS1 hq
  have h_card_pos : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have h0 := hs.2.1
    rw [Fintype.card_prod, Fintype.card_sum] at h0
    rw [Fintype.card_prod]
    push_cast at h0 ⊢
    nlinarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card (L ≃ₐ[ℚ] L)) : (0 : ℝ) ≤ _)]
  have h_bdd_coeff_cond : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a :=
    ⟨fun P hP => ⟨fun i => (hs.1 P hP).1 (Sum.inl i.1, i.2), fun i m μ => (hs.1 P hP).2 (Sum.inl i.1, i.2) m μ⟩,
      h_card_pos, hs.2.2⟩
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ × (L ≃ₐ[ℚ] L)) ⊕ (σ' × (L ≃ₐ[ℚ] L)) :=
    Equiv.sumProdDistrib σ σ' (L ≃ₐ[ℚ] L)
  have e1 : (fun P => Sum.elim (a P) (a' P)) = fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have e2 : Sum.elim (scaled_pair_of_spectral_projections w X) (scaled_pair_of_spectral_projections w Y') = scaled_pair_of_spectral_projections w witt_vec_fn ∘ eq.symm := by
    funext i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have left_kernel_of_one_minus_eps : w.approximation_with_fixed_radius ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (scaled_pair_of_spectral_projections w X) (scaled_pair_of_spectral_projections w Y')) B e := by
    rw [e1, e2]; exact main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.equiv_reindex hs (h witt_vec_fn (by convert hU)) eq
  have htJ : w.chain_and_tails_property ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (scaled_pair_of_spectral_projections w X) (scaled_pair_of_spectral_projections w Y')) := by
    rw [e1, e2]
    exact equidistribution_independence_galois_twist.equidistribution_reindexing_invariance (shifted_weight_sieve_decomposition.main_construction_property_shifted_weight_sieve_decomposition hS1 hreg.2.1 hs h_pow_bound_8 h_det_norm_lower_bound (by convert hU)) eq
  have htA : w.chain_and_tails_property ω S n a (scaled_pair_of_spectral_projections w X) :=
    shifted_weight_sieve_decomposition.main_construction_property_shifted_weight_sieve_decomposition hS1 hreg.2.1 h_bdd_coeff_cond (fun α => h_pow_bound_8 (Sum.inl α)) (fun α => h_det_norm_lower_bound (Sum.inl α)) hX
  refine main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.drop hreg htJ htA ?_ hB he left_kernel_of_one_minus_eps
  intro P hP
  have hSp : P ∈ w.multiplicative_submultiplicative := hreg.2.1 (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with q_zero_eq
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ γ, Q ≤ Sum.elim q q' γ := fun γ => max_le (h_pow_bound_8 γ P hP) (Nat.ceil_le.2 (h_det_norm_lower_bound γ P hP))
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have h_card_bound_10 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have h_sum_bound_3 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ delta_i S := by
    rw [div_le_iff₀ h_log_height_nonneg_2, additive_combinatorics_sieve.delta_i, inv_pow]
    have s_pow_20_pos : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left h_card_bound_10 (inv_nonneg.2 s_pow_20_pos.le)
  obtain ⟨E, hE, hiX⟩ := equidistribution_independence_galois_twist.existence_of_decomposing_map w hSp n Q hPQ (fun α => hQ (Sum.inl α)) X hX2 hY.1
    hYX.symm
  obtain ⟨E', h_k_exists_2, deriv_norm_sq_integrable⟩ := equidistribution_independence_galois_twist.existence_of_decomposing_map w hSp n Q hPQ (fun α => hQ (Sum.inr α)) Y' hY hiX.1
    (hiX.symm.mono (fun o o' h => by funext α; exact congrFun h α) fun _ _ h => h)
  have h_mem_span_3 : Indep (fun o i => E i o) (fun o i => E' i o) :=
    deriv_norm_sq_integrable.symm.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => congrArg Prod.snd h
  refine ⟨E, E', ⟨sum_elim_of_independent_uniform_families hE.1 h_k_exists_2.1 h_mem_span_3, ?_⟩, ?_⟩
  · rintro (⟨α, τ⟩ | ⟨α, τ⟩)
    · exact (hE.2 α τ).trans h_sum_bound_3
    · exact (h_k_exists_2.2 α τ).trans h_sum_bound_3
  · refine deriv_norm_sq_integrable.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => ?_
    replace h := Prod.ext_iff.1 h
    show (fun i => scaled_pair_of_spectral_projections w X i o, fun i => E i o) = (fun i => scaled_pair_of_spectral_projections w X i o', fun i => E i o')
    rw [Prod.mk.injEq]
    refine ⟨funext fun i => ?_, h.2⟩
    have hx : X i.1 o = X i.1 o' := congrFun h.1 i.1
    show i.2 • lift_vec_to_O (w.basis_poly_term 1) (X i.1 o) = i.2 • lift_vec_to_O (w.basis_poly_term 1) (X i.1 o')
    rw [hx]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
