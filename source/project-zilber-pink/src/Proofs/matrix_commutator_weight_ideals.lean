import Proofs.block_diag_pos_def
import Proofs.rational_matrix_cast_compat
import Proofs.analytic_branch_covering
import Proofs.rational_span_characterization
import Proofs.antisymmetric_lie_algebra
import Proofs.coproduct_map_properties

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.A
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (fin_g_coproduct)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (submodule_is_closed_under_commutator inner_derivation_mod)
open theta_series_lie_algebra.good_uniformization_hypotheses (int_to_real_matrix_map)
open almost_complex_lattice_automorphic.group_action_analytic_solution (full_point good_set_conditions conjugate_by_gamma_group_action_analytic_solution)
open almost_complex_lattice_automorphic.group_action_analytic_solution.rational_cast_linear_maps (generating_mul mod_p_map matrix_rat_cast_ad_compat matrix_rat_cast_smul_compat)

section
variable {p : Type} [Fintype p] [DecidableEq p]
theorem matrix_triple_product_expansion {R : Type} [CommRing R] (A b A' : Matrix p p R) (i k : p) : (A * b * A') i k = ∑ l, ∑ m, b l m * (A i l * A' m k) := by
  simp only [mul_apply, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
theorem matrix_single_entry_simplification {R : Type} [CommRing R] (A A' : Matrix p p R) (i l m k : p) : (A * single l m (1 : R) * A') i k = A i l * A' m k := by
  simp [matrix_triple_product_expansion, single_apply, ite_and]
theorem sum_scaled_commutator_entrywise {ι : Type} [Fintype ι] (c : ι → ℂ) (A A' : ι → Matrix p p ℂ) (b : Matrix p p ℂ) (i k : p) :
    (∑ t, c t • (A t * b * A' t - b)) i k =
      ∑ l, ∑ m, b l m * ∑ t, c t * (A t i l * A' t m k - (1 : Matrix p p ℂ) i l * (1 : Matrix p p ℂ) m k) := by
  have e := matrix_triple_product_expansion 1 b 1 i k
  rw [mul_one, one_mul] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, matrix_triple_product_expansion, smul_eq_mul]
  simp only [e, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
def map_int_to_rat (A : Matrix p p ℤ) : Matrix p p ℚ := A.map Int.cast

theorem index_type_constructor (E : data_bundle_almost_complex_lattice_automorphic) {ι : Type} [Group ι] (Γ : Subgroup ι) (ρ : ι →* Matrix p p ℤ) (r : vec_2 E.n ℚ →ₗ[ℚ] Matrix p p ℚ)
    (K : vec_2 E.n ℝ → Matrix p p ℝ) (height_zero_real : Function.Injective r) (r1 : ∀ x y, r (ad E.L ℚ x *ᵥ y) = r x * r y - r y * r x)
    (r2 : ∀ (f : ℝ →ₗ[ℚ] ℚ) y, f.mapMatrix (K y) = r (f ∘ y)) {B : Set (vec_2 E.n ℝ)} (h1 : B ⊆ E.X)
    (h2 : ∀ γ ∈ Γ, ∀ y ∈ B, ∃ y' ∈ B, K y' = int_to_real_matrix_map (ρ γ) * K y * int_to_real_matrix_map (ρ γ⁻¹))
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, i ∈ Γ) ∧ ∀ b,
      (K y - K y') * b - b * (K y - K y') = ∑ i ∈ s, c i • (int_to_real_matrix_map (ρ i) * b * int_to_real_matrix_map (ρ i⁻¹) - b)) :
    ∃ U, (∀ y ∈ B, E.compatible_tau_lie U y ∧ B ⊆ E.shifted_set U y) ∧ ∀ x ∈ U, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → ι), (∀ i, γ i ∈ Γ) ∧ ∀ i l m k,
      ∑ t, c t * (ρ (γ t) i l * ρ (γ t)⁻¹ m k - ρ 1 i l * ρ 1 m k) = r x i l * ρ 1 m k - ρ 1 i l * r x m k := by
  let matrix_conjugate : ι → Module.End ℚ (Matrix p p ℚ) := fun γ => LinearMap.mulLeftRight ℚ (map_int_to_rat (ρ γ), map_int_to_rat (ρ γ⁻¹))
  let T : vec_2 E.n ℚ →ₗ[ℚ] Module.End ℚ (Matrix p p ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ r
  have hT : ∀ x b, T x b = r x * b - b * r x := fun _ _ => rfl
  have hc : ∀ γ b, (matrix_conjugate γ - 1) b = map_int_to_rat (ρ γ) * b * map_int_to_rat (ρ γ⁻¹) - b := fun _ _ => rfl
  have mu : ∀ A A' : Matrix p p ℤ, map_int_to_rat (A * A') = map_int_to_rat A * map_int_to_rat A' := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have c1 : ∀ γ δ, matrix_conjugate (γ * δ) = matrix_conjugate γ * matrix_conjugate δ := fun γ δ => LinearMap.ext fun b => by
    show map_int_to_rat (ρ (γ * δ)) * b * map_int_to_rat (ρ (γ * δ)⁻¹) = map_int_to_rat (ρ γ) * (map_int_to_rat (ρ δ) * b * map_int_to_rat (ρ δ⁻¹)) * map_int_to_rat (ρ γ⁻¹)
    simp only [_root_.mul_inv_rev, map_mul, mu, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => matrix_conjugate γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, matrix_conjugate γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ (mul_mem hγ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show matrix_conjugate γ * matrix_conjugate δ - 1 - (matrix_conjugate γ - 1) - (matrix_conjugate δ - 1) = (matrix_conjugate γ - 1) * (matrix_conjugate δ - 1) by noncomm_ring] at this
    exact this
  let q : Matrix p p ℚ →+* Matrix p p ℝ := (Rat.castHom ℝ).mapMatrix
  have q0 : ∀ A, int_to_real_matrix_map A = q (map_int_to_rat A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  have q_bracket_bound : ∀ (f : ℝ →ₗ[ℚ] ℚ) A M, f.mapMatrix (q A * M) = A * f.mapMatrix M := fun f A M => Matrix.ext fun i k =>
    (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => generating_mul f (M j k) (A i j))
  have pm_identity : ∀ (f : ℝ →ₗ[ℚ] ℚ) A M, f.mapMatrix (M * q A) = f.mapMatrix M * A := fun f A M => Matrix.ext fun i k =>
    (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => (congrArg f (mul_comm _ _)).trans
      ((generating_mul f (M i j) (A j k)).trans (mul_comm _ _)))
  have ev_negation_identity : ∀ (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) A, f.mapMatrix (t • q A) = f t • A := fun f t A =>
    Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((generating_mul f t _).trans (mul_comm _ _))
  have four_arg_typed_product : ∀ (f : ℝ →ₗ[ℚ] ℚ) y y', r (f ∘ (y - y')) = r (f ∘ y) - r (f ∘ y') := fun f y y' =>
    (congrArg r (funext fun i => map_sub f _ _)).trans (map_sub r _ _)
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ (y - y') ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, bound_iterated, k_leq_R_bound⟩ := h3 y hy y' hy'
    have : T (f ∘ (y - y')) = ∑ i ∈ s, f (c i) • (matrix_conjugate i - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (k_leq_R_bound (q b))
      simp only [q0, ← map_mul, ← map_sub q, map_sub f.mapMatrix, map_sum, q_bracket_bound, pm_identity, ev_negation_identity, r2] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, four_arg_typed_product, e]
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (bound_iterated i hi))
  refine ⟨𝒜.comap T, fun y hy => ⟨⟨h1 hy, fun x hx x' hx' => ?_, fun x hx => toR_mem_span_toR.2 fun f => ?_⟩,
    fun y' h => ⟨h1 h, toR_mem_span_toR.2 (v1 _ h _ hy)⟩⟩, fun x hx => ?_⟩
  · rw [Submodule.mem_comap, show T (ad E.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, r1]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx))
  · rw [ad_map_linear_eq, ad_antisymmetric_simultaneous_diagonalization_lie]
    obtain ⟨w, bound_iterated, k_leq_R_bound⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨y', c2, abs_le_one_cases⟩ := h2 γ hγ y hy
      refine ⟨_, v1 _ c2 y hy f, ?_⟩
      rw [four_arg_typed_product, ← r2 f y', abs_le_one_cases, q0, q0, pm_identity, q_bracket_bound, r2]
      rfl)) : 𝒜 ≤ ((𝒜.comap T).map r).comap (LinearMap.applyₗ (r (f ∘ y)))) hx
    exact neg_mem (height_zero_real (k_leq_R_bound.trans ((hT x _).trans (r1 x _).symm)) ▸ bound_iterated)
  · obtain ⟨n, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le hx)
    choose γ g1 g2 using fun i => (t i).2
    refine ⟨n, fun i => c i, γ, g1, fun i l m k => ?_⟩
    have o : map_int_to_rat (ρ 1) = 1 := (congrArg map_int_to_rat (map_one ρ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one)
    have e : ∑ t, c t • (map_int_to_rat (ρ (γ t)) * single l m 1 * map_int_to_rat (ρ (γ t)⁻¹) - map_int_to_rat (ρ 1) * single l m 1 * map_int_to_rat (ρ 1)) =
        r x * single l m 1 * map_int_to_rat (ρ 1) - map_int_to_rat (ρ 1) * single l m 1 * r x := by
      rw [o, mul_one, mul_one, one_mul, ← hT, ← ht, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl
    have e' := congrArg (fun M => ((M i k : ℚ) : ℂ)) e
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, matrix_single_entry_simplification, smul_eq_mul, map_int_to_rat, map_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_intCast] using e'
end

theorem error_bound_for_injective_evaluation {D : data_bundle_almost_complex_lattice_automorphic} {k : nat_le_mul_class D.n} (e : D.shift_deriv k = k) (H : ℕ → Submodule ℂ (sq_matrix D.n ℂ))
    (h : ∀ a ∈ k, ∀ s, ∀ b ∈ H s, mod_p_map ℂ (ad D.L ℚ a) * b - b * mod_p_map ℂ (ad D.L ℚ a) ∈ H (s + 1)) (m : ℕ) :
    ∀ a ∈ k, ∀ s, ∀ b ∈ H s, mod_p_map ℂ (ad D.L ℚ a) * b - b * mod_p_map ℂ (ad D.L ℚ a) ∈ H (s + 1 + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro a ha s b hb
    induction e.ge ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, h1, a', h2, rfl⟩ := hx
      have := sub_mem (h a h1 _ _ (ih a' h2 s b hb)) (Nat.add_right_comm _ 1 m ▸ ih a' h2 _ _ (h a h1 s b hb))
      rw [ad_antisymmetry_lie_algebra_adjoint_properties, map_sub, map_mul, map_mul]
      convert this using 1
      noncomm_ring
    | zero => rw [ad_zero_simultaneous_diagonalization_lie, map_zero, zero_mul, mul_zero, sub_zero]; exact zero_mem _
    | add x y hx hy a a' => rw [ad_additive_adjoint_structure_constants, map_add, add_mul, mul_add, add_sub_add_comm]; exact add_mem (a (e.le hx)) (a' (e.le hy))
    | smul t x hx a => rw [ad_smul_linear_bilinear_symplectic_bounds, matrix_rat_cast_smul_compat, smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (a (e.le hx))

variable {g r : ℕ}
def wt : fin_g_coproduct (g + r) → ℕ := Sum.elim (Fin.addCases (fun _ => 1) fun _ => 0) (Fin.addCases (fun _ => 1) fun _ => 2)
theorem with_top_int_cases (i : fin_g_coproduct (g + r)) : (∃ i', i = Sum.map (Fin.castAdd r) (Fin.castAdd r) i' ∧ wt i = 1) ∨
    (wt i = 0 ∧ ∀ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r), theta_series_lie_algebra.fixes_low_vectors γ → ∀ l, γ.1 l i = (1 : matrix_quadratic_form_bounds.matrix_over _ ℤ) l i) ∨
      wt i = 2 ∧ ∀ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r), theta_series_lie_algebra.fixes_low_vectors γ → ∀ l, γ.1 i l = (1 : matrix_quadratic_form_bounds.matrix_over _ ℤ) i l := by
  rcases i with i | i <;> induction i using Fin.addCases with
  | left i => first | exact .inl ⟨.inl i, rfl, by simp [wt]⟩ | exact .inl ⟨.inr i, rfl, by simp [wt]⟩
  | right i => first
    | exact .inr (.inl ⟨by simp [wt], fun γ h l => by simpa [theta_series_lie_algebra.low, one_apply, Pi.single_apply] using congrFun (h i) l⟩)
    | refine .inr (.inr ⟨by simp [wt], fun γ h l => ?_⟩)
      have := congrArg (theta_series_lie_algebra.low ℤ g i ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
      have e : theta_series_lie_algebra.low ℤ g i ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g i)) 1 := by
        ext (k | k) <;> simp [theta_series_lie_algebra.low, J, one_apply, Pi.single_apply, eq_comm]
      simp only [← vecMul_vecMul, vecMul_transpose, h i, e, neg_vecMul, neg_inj] at this
      simpa [one_apply, Pi.single_apply, eq_comm] using congrFun this l
theorem matrix_entry_factorization_analytic_functions_and_invariant_measures (n : Type) {i l : fin_g_coproduct (g + r)} (h : wt l ≤ wt i) : ∃ (e : ℤ) (P Q : (fin_g_coproduct g ⊕ n) ⊕ Unit), (wt l < wt i → e = 0) ∧
    (∀ A : Matrix n n ℚ, fromBlocks (fromBlocks 0 0 0 A) 0 0 0 P Q = 0) ∧ ∀ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r), theta_series_lie_algebra.fixes_low_vectors γ → ∀ δ,
      γ.1 i l = e * fromBlocks (fromBlocks (theta_series_lie_algebra.submatrix_top_left_sum_type γ.1) 0 0 δ) 0 0 1 P Q := by
  have k : (∀ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r), theta_series_lie_algebra.fixes_low_vectors γ → γ.1 i l = (1 : matrix_quadratic_form_bounds.matrix_over _ ℤ) i l) → _ := fun k => (⟨(1 : matrix_quadratic_form_bounds.matrix_over _ ℤ) i l, .inr (), .inr (),
    fun h => one_apply_ne fun e => h.ne' (congrArg wt e), fun _ => rfl, fun γ a _ => (k γ a).trans (mul_one _).symm⟩ :
    ∃ (e : ℤ) (P Q : (fin_g_coproduct g ⊕ n) ⊕ Unit), (wt l < wt i → e = 0) ∧ (∀ A : Matrix n n ℚ, fromBlocks (fromBlocks 0 0 0 A) 0 0 0 P Q = 0) ∧
      ∀ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r), theta_series_lie_algebra.fixes_low_vectors γ → ∀ δ, γ.1 i l = e * fromBlocks (fromBlocks (theta_series_lie_algebra.submatrix_top_left_sum_type γ.1) 0 0 δ) 0 0 1 P Q)
  rcases with_top_int_cases i with ⟨i, rfl, a⟩ | a | a
  · rcases with_top_int_cases l with ⟨l, rfl, b⟩ | b | b
    exacts [⟨1, .inl (.inl i), .inl (.inl l), by omega, fun _ => rfl, fun _ _ _ => (one_mul _).symm⟩, k (b.2 · · _), by omega]
  · rcases with_top_int_cases l with ⟨l, rfl, b⟩ | b | b
    exacts [by omega, k (b.2 · · _), by omega]
  · exact k (a.2 · · _)

def low {n : Type} (𝔥 : Submodule ℂ (Matrix (fin_g_coproduct (g + r) ⊕ n) (fin_g_coproduct (g + r) ⊕ n) ℂ)) (s : ℕ) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {b | ∃ b₁, (∀ i k, wt k + 2 < wt i + s → b₁ i k = 0) ∧ fromBlocks b₁ 0 0 b ∈ 𝔥}
  zero_mem' := ⟨0, fun _ _ _ => rfl, by rw [fromBlocks_zero]; exact zero_mem _⟩
  add_mem' := fun ⟨a, h, m⟩ ⟨b, h', m'⟩ => ⟨a + b, fun i k e => by rw [Matrix.add_apply, h i k e, h' i k e, add_zero],
    by simpa only [fromBlocks_add, add_zero] using add_mem m m'⟩
  smul_mem' := fun t _ ⟨a, h, m⟩ => ⟨t • a, fun i k e => by rw [Matrix.smul_apply, h i k e, smul_zero],
    by simpa only [fromBlocks_smul, smul_zero] using 𝔥.smul_mem t m⟩
theorem power_bounds (i : fin_g_coproduct (g + r)) : wt i ≤ 2 := by rcases with_top_int_cases i with ⟨_, -, a⟩ | a | a <;> omega
variable {B : augmented_filter_structure g}
def exp_quadratic_approx (b : Fin B.transfer_structure_transfer_structure_and_integral_closure.n → matrix_quadratic_form_bounds.matrix_over g ℤ) (F : Type) [CommRing F] :
    vec_2 B.E.n F →ₗ[F] Matrix ((fin_g_coproduct g ⊕ Fin B.D.n) ⊕ Unit) ((fin_g_coproduct g ⊕ Fin B.D.n) ⊕ Unit) F := Fintype.linearCombination F fun i =>
  (fromBlocks (Sum.elim (fun i => fromBlocks (b i) 0 0 0) (fun i => fromBlocks 0 0 0 (B.D.L.c i)) (B.e.symm i)) 0 0 0).map Int.cast
theorem linear_combination_eval_analytic_functions_and_invariant_measures (b : Fin B.transfer_structure_transfer_structure_and_integral_closure.n → matrix_quadratic_form_bounds.matrix_over g ℤ) (F : Type) [CommRing F] (x x') :
    exp_quadratic_approx b F (transfer_structure_congruence.probability_x B.e x x') = fromBlocks (fromBlocks (transfer_structure_congruence.def_family_of_subgroups.threshold_count F b x) 0 0 (ad B.D.L F x')) 0 0 0 := by
  rw [exp_quadratic_approx, Fintype.linearCombination_apply, ← B.e.sum_comp, transfer_structure_congruence.def_family_of_subgroups.rank_equals_kR, ad]
  ext ((i | i) | i) ((k | k) | k) <;> simp [Matrix.sum_apply, transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.coprod_map_apply_inl, transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.coprod_map_apply_inr]

theorem connected_set_existence (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (j : six_condition_conjunction_structure) {L M : ℕ} (G : automorphic_data_structure_automorphic_transfer_framework B r L M) {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (full_point G.to_transfer_data d e)} {Γ} {𝔥 : Submodule ℂ (group_action_analytic_solution.matrix_over G.to_transfer_data ℂ)} (block_to_move_alt : good_set_conditions h S Γ) (cn : IsConnected S) (lie : submodule_is_closed_under_commutator 𝔥)
    (co_exp_ad_eq_xi : ∀ γ ∈ Γ, inner_derivation_mod 𝔥 (conjugate_by_gamma_group_action_analytic_solution ℂ γ)) (fromBlocks_2 : ∀ b ∈ 𝔥, ∃ b₁ b₂, b = fromBlocks b₁ 0 0 b₂) :
    ∃ U : nat_le_mul_class B.E.n, (∀ p ∈ S, B.E.compatible_tau_lie U (B.shifted_value (G.scaled_y0 p.2.1)) ∧ ∀ q ∈ S, B.shifted_value (G.scaled_y0 q.2.1) ∈ B.E.shifted_set U (B.shifted_value (G.scaled_y0 p.2.1))) ∧
      ∀ k : nat_le_mul_class B.D.n, B.D.shift_deriv k = k → (∀ a ∈ k, transfer_structure_congruence.probability_x B.e 0 a ∈ U) → ∀ z ∈ real_span_lie k, fromBlocks 0 0 0 (ad B.D.L ℂ (unit_conjugate z)) ∈ 𝔥 := by
  obtain ⟨R, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := exists_block_diagonal_realization a x j G
  obtain ⟨b, -, product_height⟩ := transfer_structure_congruence.def_family_of_subgroups.good_config_implies_basis B.pi_single_one_degree_bound
  have approximation_step_ten : ∀ p ∈ S, p.2.1 ∈ G.to_transfer_data.X := fun p hp => (block_to_move_alt.mem p hp).2 1 (one_mem _)
  have eK : ∀ p ∈ S, exp_quadratic_approx b ℝ (B.shifted_value (G.scaled_y0 p.2.1)) = (2 : ℝ)⁻¹ • R.K p.2.1 := fun p hp => by
    rw [r2, augmented_filter_structure.shifted_value, linear_combination_eval_analytic_functions_and_invariant_measures, product_height.cast_to_complex (theta_series_lie_algebra.delta_i (G.scaled_y0 p.2.1).1) (approximation_step_ten p hp).1.2]
    simp only [fromBlocks_smul, smul_zero, inv_smul_smul₀ (two_ne_zero' ℝ)]
  obtain ⟨U, u1, double_submodule_via_product⟩ := index_type_constructor B.E Γ R.ρ (exp_quadratic_approx b ℚ) (exp_quadratic_approx b ℝ) (B := (fun p => B.shifted_value (G.scaled_y0 p.2.1)) '' S) (fun y y' e => by
      obtain ⟨y₁, y₂, rfl⟩ := transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.coprod_map_surjective B.e y
      obtain ⟨tensor_compat_var, y₂', rfl⟩ := transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.coprod_map_surjective B.e y'
      simp only [linear_combination_eval_analytic_functions_and_invariant_measures, fromBlocks_inj] at e
      rw [product_height.coord_injective e.1.1, ad_L_injective_char_zero B.D.mem e.1.2.2.2]) (fun y y' => by
      obtain ⟨y₁, y₂, rfl⟩ := transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.coprod_map_surjective B.e y
      obtain ⟨tensor_compat_var, y₂', rfl⟩ := transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.coprod_map_surjective B.e y'
      simp only [B.prod_card_bound.1, transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_mul_vec_equivalence_block_matrix_properties, linear_combination_eval_analytic_functions_and_invariant_measures, fromBlocks_mul, product_height.commutator_x, ad_antisymmetry_lie_algebra_adjoint_properties, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero,
        add_zero, mul_zero])
    (fun f y => by
      have : ∀ (t : ℝ) (n : ℤ), f (t * n) = f t * n := fun t n => by rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
      rw [exp_quadratic_approx, exp_quadratic_approx, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => Matrix.ext fun l m => this _ _)
    (by rintro _ ⟨p, hp, rfl⟩; exact (B.prod_card_bound.2.1 _ _).2 ⟨product_height.bij.1 (approximation_step_ten p hp).1.2, (G.c.bij.1 _ (approximation_step_ten p hp).2).1⟩)
    (fun γ hγ => Set.forall_mem_image.2 fun p hp => ⟨_, ⟨_, block_to_move_alt.u_range_countable γ hγ p hp, rfl⟩, by
      rw [eK _ (block_to_move_alt.u_range_countable γ hγ p hp), eK p hp, mul_smul_comm, smul_mul_assoc, ← minimum_exponential_sum_implies_zero_derivative γ _ (approximation_step_ten p hp)]
      rfl⟩) (Set.forall_mem_image.2 fun p hp => Set.forall_mem_image.2 fun q hq => by
      obtain ⟨s, t, bound_iterated, k_leq_R_bound⟩ := group_action_analytic_solution.kappa_additive group_action_analytic_solution.subfield_containment_proof group_action_analytic_solution.matrix_inverse_and_det_derivative_proof (group_action_analytic_solution.mem_open_map_mul group_action_analytic_solution.subfield_containment_proof group_action_analytic_solution.imaginary_direction_estimate_instance group_action_analytic_solution.lattice_basis_property_instance group_action_analytic_solution.invariant_function_constancy_group_action_analytic_solution_3 group_action_analytic_solution.analytic_constant_on_preconnected_set_group_action_analytic_solution_3) _ d e h S Γ block_to_move_alt cn _ R p hp q hq
      refine ⟨s, fun i => 2⁻¹ * t i, bound_iterated, fun b => ?_⟩
      simp only [eK p hp, eK q hq, ← smul_sub, smul_mul_assoc, mul_smul_comm, k_leq_R_bound, Finset.smul_sum, smul_smul])
  refine ⟨U, fun p hp => ⟨(u1 _ ⟨p, hp, rfl⟩).1, fun q hq => (u1 _ ⟨p, hp, rfl⟩).2 ⟨q, hq, rfl⟩⟩, fun k pf hk => ?_⟩
  have step : ∀ y ∈ k, ∀ s b₁ b₂, (∀ i k, wt k + 2 < wt i + s → b₁ i k = 0) →
      (∀ a ∈ 𝔥, a * fromBlocks b₁ 0 0 b₂ - fromBlocks b₁ 0 0 b₂ * a ∈ 𝔥) →
      mod_p_map ℂ (ad B.D.L ℚ y) * b₂ - b₂ * mod_p_map ℂ (ad B.D.L ℚ y) ∈ low 𝔥 (s + 1) := fun y hy s b₁ b₂ lo fiber_norm_scaling => by
    obtain ⟨n, c, γ, g1, g2⟩ := double_submodule_via_product _ (hk y hy)
    simp only [linear_combination_eval_analytic_functions_and_invariant_measures, map_zero, r1] at g2
    refine ⟨∑ t, c t • (matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special ℂ (γ t).1.1 * b₁ * matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special ℂ (γ t)⁻¹.1.1 - b₁), fun i k e => ?_, ?_⟩
    · rw [sum_scaled_commutator_entrywise]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
      have n1 := mt (lo l m) n0
      have o : (1 : matrix_quadratic_form_bounds.matrix_over (g + r) ℂ) = matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special ℂ (1 : group_action_analytic_solution.multiplicative_submultiplicative G.to_transfer_data).1.1 := (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
      have P : ∀ δ : group_action_analytic_solution.multiplicative_submultiplicative G.to_transfer_data, theta_series_lie_algebra.fixes_low_vectors δ.1.1 := fun δ => theta_series_lie_algebra.bounded_element_satisfies_condition a.l δ.1.2
      simp only [o, matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special, map_apply]
      by_cases c1 : wt l < wt i
      · obtain ⟨e, _, _, d1, -, d2⟩ := matrix_entry_factorization_analytic_functions_and_invariant_measures Unit c1.le
        simp only [d2 _ (P _) 0, d1 c1, zero_mul, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      by_cases c2 : wt k < wt m
      · obtain ⟨e, _, _, d1, -, d2⟩ := matrix_entry_factorization_analytic_functions_and_invariant_measures Unit c2.le
        simp only [d2 _ (P _) 0, d1 c2, zero_mul, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      obtain ⟨e₁, P₁, Q₁, -, d1, d2⟩ := matrix_entry_factorization_analytic_functions_and_invariant_measures (Fin B.D.n) (show wt l ≤ wt i by omega)
      obtain ⟨e₂, P₂, Q₂, -, d3, D4_vec_mul_injective⟩ := matrix_entry_factorization_analytic_functions_and_invariant_measures (Fin B.D.n) (show wt k ≤ wt m by omega)
      have := congrArg ((e₁ * e₂ : ℂ) * ·) (g2 P₁ Q₁ P₂ Q₂)
      simp only [d1, d3, Rat.cast_zero, zero_mul, mul_zero, sub_zero, Finset.mul_sum] at this
      refine (Finset.sum_congr rfl fun t _ => ?_).trans this
      rw [d2 _ (P _) (γ t).2.1.1, D4_vec_mul_injective _ (P _) (γ t)⁻¹.2.1.1, d2 _ (P 1) (1 : group_action_analytic_solution.multiplicative_submultiplicative G.to_transfer_data).2.1.1, D4_vec_mul_injective _ (P 1) (1 : group_action_analytic_solution.multiplicative_submultiplicative G.to_transfer_data).2.1.1]
      simp only [Int.cast_mul]
      ring
    · have : mod_p_map ℂ (ad B.D.L ℚ y) * b₂ - b₂ * mod_p_map ℂ (ad B.D.L ℚ y) = ∑ t, c t • (gl_int_to_matrix_R ℂ (γ t).2.1 * b₂ * gl_int_to_matrix_R ℂ (γ t)⁻¹.2.1 - b₂) := by
        ext i k
        rw [sum_scaled_commutator_entrywise, ← mul_one (_ * b₂), ← one_mul (b₂ * _), ← mul_assoc 1, Matrix.sub_apply, matrix_triple_product_expansion, matrix_triple_product_expansion, ← gl_int_to_matrix_R_one]
        simp only [← Finset.sum_sub_distrib, ← mul_sub]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => congrArg _
          (g2 (.inl (.inr i)) (.inl (.inr l)) (.inl (.inr m)) (.inl (.inr k))).symm
      convert sum_mem fun t (_ : t ∈ Finset.univ) => 𝔥.smul_mem (c t) (co_exp_ad_eq_xi _ (g1 t) 𝔥 _ lie fiber_norm_scaling)
      have s : ∀ δ : group_action_analytic_solution.multiplicative_submultiplicative G.to_transfer_data, conjugate_by_gamma_group_action_analytic_solution ℂ δ (fromBlocks b₁ 0 0 b₂) = fromBlocks (matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special ℂ δ.1.1 * b₁ * matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special ℂ δ⁻¹.1.1) 0 0
          (gl_int_to_matrix_R ℂ δ.2.1 * b₂ * gl_int_to_matrix_R ℂ δ⁻¹.2.1) := fun δ => by
        rw [conjugate_by_gamma_group_action_analytic_solution, representation_matrix_fromBlocks, representation_matrix_fromBlocks, fromBlocks_mul, fromBlocks_mul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, ← Int.cast_mul, ← Units.val_mul,
          ← map_mul, ← Prod.fst_mul, inv_mul_cancel, Prod.fst_one, map_one, Units.val_one, Int.cast_one, one_smul]
      simp only [this, s]
      ext (i | i) (k | k) <;> simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, sub_self, smul_zero, Finset.sum_const_zero]
  have out : ∀ b ∈ low 𝔥 5, fromBlocks 0 0 0 b ∈ 𝔥 := fun b ⟨b₁, h1, h2⟩ =>
    (Matrix.ext fun i k => h1 i k (by have := power_bounds k; omega) : b₁ = 0) ▸ h2
  have a2 : ∀ y ∈ B.D.shift_deriv k, mod_p_map ℂ (ad B.D.L ℚ y) ∈ low 𝔥 5 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, y', hy', rfl⟩ := hy
      rw [ad_antisymmetry_lie_algebra_adjoint_properties, map_sub, map_mul, map_mul]
      refine step y hy 4 0 _ (fun _ _ _ => rfl) fun t ht => ?_
      obtain ⟨t₁, t₂, rfl⟩ := fromBlocks_2 t ht
      have := out _ (neg_mem (error_bound_for_injective_evaluation pf (low 𝔥) (fun y hy s b ⟨b₁, h1, h2⟩ => step y hy s b₁ b h1 fun t ht => lie t ht _ h2) 4 y' hy' 0 t₂
        ⟨t₁, fun i k e => by have := power_bounds i; omega, ht⟩))
      rwa [fromBlocks_mul, fromBlocks_mul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, mul_zero, zero_mul, add_neg_cancel, add_neg_cancel,
        add_neg_cancel, ← sub_eq_add_neg, ← neg_sub]
    | zero => rw [ad_zero_simultaneous_diagonalization_lie, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [ad_additive_adjoint_structure_constants, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [ad_smul_linear_bilinear_symplectic_bounds, matrix_rat_cast_smul_compat]; exact Submodule.smul_mem _ _ ha
  refine fun z hz => out _ ?_
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    rw [show unit_conjugate (int_to_rat_coe y) = fun i => (y i : ℂ) from funext fun _ => Complex.ofReal_ratCast _, ← matrix_rat_cast_ad_compat]
    exact a2 y (pf.ge hy)
  | zero => rw [show unit_conjugate (0 : vec_2 B.D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, ad_zero_simultaneous_diagonalization_lie]; exact zero_mem _
  | add a b _ _ ha hb => rw [show unit_conjugate (a + b) = unit_conjugate a + unit_conjugate b from funext fun _ => Complex.ofReal_add _ _, ad_additive_adjoint_structure_constants]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show unit_conjugate (t • a) = (t : ℂ) • unit_conjugate a from funext fun _ => Complex.ofReal_mul _ _, ad_smul_linear_bilinear_symplectic_bounds]; exact Submodule.smul_mem _ _ ha
end automorphic_transfer_framework.A
