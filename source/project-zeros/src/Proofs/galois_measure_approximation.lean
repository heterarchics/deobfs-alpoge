module

public import Proofs.sieve_weight_construction
public import Proofs.equivariant_lifting_mod_pn
public import Proofs.measure_lift_carry_bounds
public import Proofs.entropy_distance_bounds
public import Proofs.galois_valuation_combining

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shifted_weight_sieve_decomposition.galois_measure_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem measure_mono_modular_arithmetic_and_measure_bounds {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho

theorem outer_measure_union_le_add (A B : product_finite_type → Prop) : probability_x (fun o => A o ∨ B o) ≤ probability_x A + probability_x B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem outer_measure_subadditivity_finite_independence_outer_measure {ι : Type} [Fintype ι] (A : ι → product_finite_type → Prop) :
    probability_x (fun o => ∃ i, A i o) ≤ ∑ i, probability_x (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold probability_x
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem basis_map_additive {O D T : Type} [CommRing O] [Fintype D] [Fintype T] {m : ℕ} (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (x y : D → ZMod m) :
    basis_evaluation_map b ρ (x + y) = basis_evaluation_map b ρ x + basis_evaluation_map b ρ y := by
  funext τ
  simp only [basis_evaluation_map, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem basis_repr_of_reduction {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {n : ℕ}
    (x : vec_mod_q D n) (j : D) : b.repr (additive_combinatorics_sieve.Field.lift_vec_to_O b x) j = ((x j).val : ℤ) := by
  unfold additive_combinatorics_sieve.Field.lift_vec_to_O
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem norm_bound_by_q {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {n : ℕ} [NeZero n] (x : vec_mod_q D n) : basis_repr_max_nat_abs b (additive_combinatorics_sieve.Field.lift_vec_to_O b x) ≤ n := by
  unfold basis_repr_max_nat_abs
  refine Finset.sup_le fun j _ => ?_
  rw [basis_repr_of_reduction, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def density_x (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (hP : P ∈ w.multiplicative_submultiplicative) (n : ℕ) :
    (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  fun τ' => (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')

theorem measure_bound_galois_nonvanishing (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ} {σ : Type} {q : σ → ℕ}
    {Θ : σ → Type} {dec : (α : σ) → vec_mod_q w.D ((P : ℕ) ^ n) × Θ α → vec_mod_q w.D (q α)}
    (h_frobenius_defect_eq : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : product_finite_type → (α : σ) → vec_mod_q w.D (q α)} {F : product_finite_type → σ → vec_mod_q w.D ((P : ℕ) ^ n)} {Q : product_finite_type → (α : σ) → Θ α}
    (α : σ) (τ' : L ≃ₐ[ℚ] L) :
    probability_x (fun o => basis_evaluation_map (w.basis_poly_term 1) (density_x w P hP n) (F o α) τ' ≠ w.sieve_map_definition P n (τ' • additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (Z o α))) ≤
      probability_x (fun o => Z o α ≠ dec α (F o α, Q o α)) := by
  refine measure_mono_modular_arithmetic_and_measure_bounds fun o ho heq => ho ?_
  rw [heq, equivariant_reduction_mod_pn w hP n _ (F o α) (h_frobenius_defect_eq α (F o α) (Q o α)) τ']
  rfl

open Classical in
theorem combined_galois_measure_bound (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ tiling_type : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (tiling_type α)] {dec : (α : σ) → vec_mod_q w.D ((P : ℕ) ^ n) × Θ α → vec_mod_q w.D (q α)}
    {eigenvalue_2_decomposition_partial : (α : σ) → vec_mod_q w.D ((P : ℕ) ^ n) × tiling_type α → vec_mod_q w.D (q' α)}
    (h_frobenius_defect_eq : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (residue_map_decomp : ∀ α e θ j, (((eigenvalue_2_decomposition_partial α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : product_finite_type → (α : σ) → vec_mod_q w.D (q α)} {X' : product_finite_type → (α : σ) → vec_mod_q w.D (q' α)}
    {F F' : product_finite_type → σ → vec_mod_q w.D ((P : ℕ) ^ n)} {Q : product_finite_type → (α : σ) → Θ α} {Q' : product_finite_type → (α : σ) → tiling_type α}
    (hU : uniform_random_variable (shifted_pair (shifted_pair F Q) (shifted_pair F' Q'))) {t : ℝ}
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probability_x (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ t)
    (hX : ∀ α, probability_x (fun o => X' o α ≠ eigenvalue_2_decomposition_partial α (F' o α, Q' o α)) ≤ t) :
    w.valid_modular_assignment P n t (fun i o => basis_evaluation_map (w.basis_poly_term 1) (density_x w P hP n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2)
      (scaled_pair_of_spectral_projections w fun γ o => matrix_split_data.sum_couple Z X' γ o) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨affine_theta_formula, h_proper_action_12, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have hP2 : uniform_random_variable (shifted_pair F F') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨independent_family_measure.indep_fst affine_theta_formula, independent_family_measure.indep_fst h_proper_action_12,
    hI.mono (independent_family_measure.indep_left F Q) (independent_family_measure.indep_left F' Q')⟩
  let inverse_complexity_factor : vec_mod_q w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (w.bijectivity_of_composed_map hP n)
  let e : (σ → vec_mod_q w.D ((P : ℕ) ^ n)) × (σ → vec_mod_q w.D ((P : ℕ) ^ n)) ≃
      ((σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    (Equiv.sumArrowEquivProdArrow σ σ _).symm.trans
      ((Equiv.arrowCongr (Equiv.refl _) inverse_complexity_factor).trans (Equiv.curry _ _ _).symm)
  refine ⟨?_, ?_⟩
  · convert independent_family_measure.indep_equiv_map hP2 e using 1
    funext o i
    rcases i with ⟨γ | γ, τ'⟩ <;> rfl
  · rintro ⟨γ | γ, τ'⟩
    · exact (measure_bound_galois_nonvanishing w hP h_frobenius_defect_eq (Q := Q) γ τ').trans (one_point_weighted_sum_probabilistic_independence_bounds γ)
    · exact (measure_bound_galois_nonvanishing w hP residue_map_decomp (Q := Q') γ τ').trans (hX γ)

open Classical in
theorem combined_approximation_error_bound (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ tiling_type : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (tiling_type α)] {dec : (α : σ) → vec_mod_q w.D ((P : ℕ) ^ n) × Θ α → vec_mod_q w.D (q α)}
    {eigenvalue_2_decomposition_partial : (α : σ) → vec_mod_q w.D ((P : ℕ) ^ n) × tiling_type α → vec_mod_q w.D (q' α)}
    (h_frobenius_defect_eq : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (residue_map_decomp : ∀ α e θ j, (((eigenvalue_2_decomposition_partial α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : product_finite_type → (α : σ) → vec_mod_q w.D (q α)} {X' : product_finite_type → (α : σ) → vec_mod_q w.D (q' α)} (h_subset_4 : uniform_random_variable (shifted_pair Z X'))
    {F F' : product_finite_type → σ → vec_mod_q w.D ((P : ℕ) ^ n)} {Q : product_finite_type → (α : σ) → Θ α} {Q' : product_finite_type → (α : σ) → tiling_type α}
    (hU : uniform_random_variable (shifted_pair (shifted_pair F Q) (shifted_pair F' Q'))) {s s' : σ → ℝ}
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probability_x (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α)
    (hX : ∀ α, probability_x (fun o => X' o α ≠ eigenvalue_2_decomposition_partial α (F' o α, Q' o α)) ≤ s' α) :
    (uniform_random_variable fun o (i : σ × (L ≃ₐ[ℚ] L)) => basis_evaluation_map (w.basis_poly_term 1) (density_x w P hP n) (F o i.1) i.2 +
        basis_evaluation_map (w.basis_poly_term 1) (density_x w P hP n) (F' o i.1) i.2) ∧
      ∀ α τ', probability_x (fun o => basis_evaluation_map (w.basis_poly_term 1) (density_x w P hP n) (F o α) τ' +
          basis_evaluation_map (w.basis_poly_term 1) (density_x w P hP n) (F' o α) τ' ≠
            w.sieve_map_definition P n (τ' • additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (add_basis_repr_to_zmod (w.basis_poly_term 1) (Z o α) (additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (X' o α))))) ≤
        s α + s' α + (Fintype.card w.D : ℝ) * q' α / q α := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨affine_theta_formula, h_proper_action_12, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have h_finite_int_field : Indep F' F :=
    (hI.mono (independent_family_measure.indep_left F Q) (independent_family_measure.indep_left F' Q')).symm
  have hsum : uniform_random_variable fun o α => F o α + F' o α := by
    convert (Indep.rel_update (independent_family_measure.indep_fst h_proper_action_12) h_finite_int_field fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  refine ⟨?_, fun α τ' => ?_⟩
  · let inverse_complexity_factor : vec_mod_q w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.bijectivity_of_composed_map hP n)
    let e : (σ → vec_mod_q w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) inverse_complexity_factor).trans (Equiv.curry _ _ _).symm
    convert independent_family_measure.indep_equiv_map hsum e using 1
    funext o i
    exact (congrFun (basis_map_additive (w.basis_poly_term 1) (density_x w P hP n) (F o i.1) (F' o i.1)) i.2).symm
  obtain ⟨h_z_nonneg, -, h_indep_pair_4⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_subset_4
  have h_nonneg_product_27 : uniform_random_variable fun o => Z o α := ((indep_pi_iff (E := fun α o => Z o α)).1 h_z_nonneg).1 α
  have h_ae_linear : Indep (fun o => Z o α) (fun o => additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (X' o α)) :=
    h_indep_pair_4.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := lift_carry_failure_bound (w.basis_poly_term 1) h_nonneg_product_27 h_ae_linear (B := q' α) fun o => norm_bound_by_q (w.basis_poly_term 1) (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = eigenvalue_2_decomposition_partial α (F' o α, Q' o α) →
      additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (add_basis_repr_to_zmod (w.basis_poly_term 1) (Z o α) (additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (X' o α))) =
        additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (Z o α) + additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (X' o α) →
      basis_evaluation_map (w.basis_poly_term 1) (density_x w P hP n) (F o α) τ' + basis_evaluation_map (w.basis_poly_term 1) (density_x w P hP n) (F' o α) τ' =
        w.sieve_map_definition P n (τ' • additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (add_basis_repr_to_zmod (w.basis_poly_term 1) (Z o α) (additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, smul_add, map_add, h1, h2, equivariant_reduction_mod_pn w hP n _ (F o α) (h_frobenius_defect_eq α _ _) τ',
      equivariant_reduction_mod_pn w hP n _ (F' o α) (residue_map_decomp α _ _) τ']
    rfl
  calc _ ≤ probability_x (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ eigenvalue_2_decomposition_partial α (F' o α, Q' o α)) ∨
          additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (add_basis_repr_to_zmod (w.basis_poly_term 1) (Z o α) (additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (X' o α))) ≠
            additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (Z o α) + additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (X' o α)) :=
        measure_mono_modular_arithmetic_and_measure_bounds fun o ho => by
          by_contra hc
          push_neg at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := outer_measure_union_le_add _ _
    _ ≤ _ := add_le_add (outer_measure_union_le_add _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (one_point_weighted_sum_probabilistic_independence_bounds α) (hX α)) hw

theorem decomposition_distance_bound_via_entropy {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {O D T : Type} [CommRing O] [Fintype D]
    [DecidableEq D] [Fintype T] {m : ℕ} [NeZero m] (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m)
    (hR : Function.Injective (basis_evaluation_map b ρ)) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {Θ : σ → Type} [∀ α, Fintype (Θ α)] {Z : product_finite_type → (α : σ) → vec_mod_q D (q α)} (h_mem_z : uniform_random_variable Z)
    {dec : (α : σ) → vec_mod_q D m × Θ α → vec_mod_q D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : product_finite_type → σ → vec_mod_q D m} {Q : product_finite_type → (α : σ) → Θ α} (affine_theta_formula : uniform_random_variable (shifted_pair F Q)) {s : σ → ℝ}
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, probability_x (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α) (h₁ : ∑ α, s α ≤ 1) :
    dist (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W (shifted_pair (fun o (i : σ × T) => basis_evaluation_map b ρ (F o i.1) i.2) Q)) ≤
      2 * sqrt_three_tau_power_plus_tau_h (∑ α, s α) (Real.log (Fintype.card ((α : σ) → vec_mod_q D (q α)))) := by
  have almost_every : kernel_quotient_path_construction W (shifted_pair (fun o (i : σ × T) => basis_evaluation_map b ρ (F o i.1) i.2) Q) = kernel_quotient_path_construction W (shifted_pair F Q) := by
    refine W_eq_of_mutual_equiv (fun a c e => ?_) (fun a c e => ?_)
    · have e1 : F a = F c := congrArg Prod.fst e
      have e2 : Q a = Q c := congrArg Prod.snd e
      show (fun i : σ × T => basis_evaluation_map b ρ (F a i.1) i.2, Q a) = (fun i : σ × T => basis_evaluation_map b ρ (F c i.1) i.2, Q c)
      rw [e1, e2]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext (funext fun α => hR (funext fun τ => ?_)) e2
      exact congrFun e1 (α, τ)
  set G : product_finite_type → (α : σ) → vec_mod_q D (q α) := fun o α => dec α (F o α, Q o α) with hG
  have existence_of_differentiable_determinant_function : Setoid.ker (shifted_pair F Q) = Setoid.ker G := by
    ext a c
    show (F a, Q a) = (F c, Q c) ↔ G a = G c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' : ∀ α, (F a α, Q a α) = (F c α, Q c α) := fun α => hinj α (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (Prod.mk.inj (e' α)).1, funext fun α => (Prod.mk.inj (e' α)).2⟩
  have h_kernel_bound_2 : kernel_quotient_path_construction W (shifted_pair F Q) = kernel_quotient_path_construction W G := by unfold kernel_quotient_path_construction; rw [existence_of_differentiable_determinant_function]
  rw [almost_every, h_kernel_bound_2]
  have gamma_reduced_eq : Loc G := affine_theta_formula.1.comp fun x : (σ → vec_mod_q D m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : product_finite_type → (α : σ) → vec_mod_q D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → vec_mod_q D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, s α := Finset.sum_nonneg fun α _ => (measureReal_nonneg).trans (one_point_weighted_sum_probabilistic_independence_bounds α)
  refine dist_bound_by_agreement_fraction W h_mem_z.1 gamma_reduced_eq (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (measure_mono_modular_arithmetic_and_measure_bounds (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((outer_measure_subadditivity_finite_independence_outer_measure _).trans (Finset.sum_le_sum fun α _ => one_point_weighted_sum_probabilistic_independence_bounds α))
  by_contra hc
  push_neg at hc
  exact ho (funext fun α => hc α)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shifted_weight_sieve_decomposition.galois_measure_approximation
