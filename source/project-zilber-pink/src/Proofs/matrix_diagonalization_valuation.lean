import Proofs.rank_bound_monotonicity
import Proofs.bordered_matrix_killing_form
import Proofs.galois_valuation_orthogonality

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework.analytic_root_selection
open Matrix MvPolynomial almost_complex_lattice_automorphic fast_growing_bounds_algebraic.tower_exp_and_integral_bounds Filter
open almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form (fromBlocks_2)
open almost_complex_lattice_automorphic.H.galois_valuation_matrix_polynomial (algebraic_closure_Q_in_C integral_dependence_via_adjoin)
variable {R : ℕ}

theorem adjoint_on_torus_eigenvector {ι : Type} [Fintype ι] {J : Matrix ι ι ℂ} {u : ι → ℂ} {μ : ℂ} (l : Fintype.card ι ≤ R) (h : ∀ i j, vanishing_ideal_cone_geometry R (J i j))
    (e : J *ᵥ u = μ • u) (z : u ≠ 0) : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[5] R) μ := by
  classical
  obtain ⟨i₀, z⟩ := Function.ne_iff.1 z
  have l' := (l.trans (power_ge_self R)).trans (power_ge_self _)
  let w : (ι × ι → Fin (nat_poly_bound_growth_bound_predicates R + 1)) × ι → ℂ := fun a => u a.2 / u i₀ * alg_hom_rename (nat_poly_bound_growth_bound_predicates R) (fun p : ι × ι => J p.1 p.2) a.1
  refine growth_bound_structure.submatrix_2 (B := nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates R))) (v := w) (i₀ := (0, i₀)) (fun ⟨a, i⟩ => ?_) (by simp only [w, bounded_product_zero_exponent, div_self z, mul_one])
    (nat_poly_bound_growth_bound_predicates R).factorial_pos ((factorial_le_tower_exp _).trans (power_ge_self _)) ((Fintype.card_prod _ _).trans_le
      (matrix_mul_span_mem (card_exponent_functions_bound ((Fintype.card_prod _ _).trans_le (matrix_mul_span_mem l l))) l'))
  convert (tower_exp_and_integral_bounds.L.height_sum_le_bounded_arithmetic_instances_3 fun j (_ : j ∈ Finset.univ) => (joint_multiplicity (c := fun p : ι × ι => J p.1 p.2) (k := (i, j)) (denominator_monotone (h i j) (power_ge_self R)) a).primrec_fst_of_tuple
    (z := u j / u i₀) fun b => tower_exp_and_integral_bounds.L.lift_to_extended_index (v := w) (b, j)).mono (B' := nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates R))) (by simpa using matrix_mul_span_mem l' le_rfl) using 1
  have : μ * u i = ∑ j, J i j * u j := (congrFun e i).symm
  simp only [w]
  rw [mul_assoc, ← mul_assoc μ, ← mul_div_assoc, this, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem eigenvector_existence_bounded {ι : Type} [Fintype ι] {J : Matrix ι ι ℂ} {μ : ℂ} (b : growth_param_conditions R) (l : Fintype.card ι ≤ R) (h : ∀ i j, vanishing_ideal_cone_geometry R (J i j))
    (m : vanishing_ideal_cone_geometry R μ) : complex_invariance (A 1 R) fun u : ι → ℂ => J *ᵥ u = μ • u := fun _ u _ u' q k => funext fun i => by
  have r : 2 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have p : ∀ c j, vanishing_ideal_cone_geometry R c → analytic_path_structure (nat_poly_bound_growth_bound_predicates^[8] R) (C c * X (j, ()) : MvPolynomial (ι × Unit) ℂ) := fun c j a =>
    mv_poly_height_bound_mul (by simpa using l) (constant_polynomial_valuation a) (variable_satisfies (by omega) _) r
  have e : ∀ u : ι → ℂ, (J *ᵥ u) i = (μ • u) i ↔ eval (fun j : ι × Unit => u j.1) (∑ j, C (J i j) * X (j, ())) =
      eval (fun j : ι × Unit => u j.1) (C μ * X (i, ())) := fun u => by simp [mulVec, dotProduct]
  exact (e u').2 ((q _ _ (mv_poly_height_bound_mono (valuation_finsum (R := nat_poly_bound_growth_bound_predicates^[8] R) (l.trans (R_le_iterated_F _ _)) fun j _ => p _ j (h i j)) (iterated_map_bound_bounded_k (k := 12) b))
    (mv_poly_height_bound_mono (p μ i m) (iterated_map_bound_bounded_k b))).1 ((e u).1 (congrFun k i)))
theorem matrix_cons_mul_vec {N : ℕ} (T : sq_matrix N ℂ) (s : ℂ) (v : Fin N → ℂ) : fromBlocks_2 1 0 T *ᵥ Fin.cons s v = Fin.cons s (T *ᵥ v) := by
  funext i
  cases i using Fin.cases <;> simp [fromBlocks_2, mulVec, dotProduct, Fin.sum_univ_succ]
theorem span_covers_top (e_map_i_idempotent : K.submodule_span_by_small_degree) (R N : ℕ) (J W : sq_matrix (N + 1) ℂ) (T : sq_matrix N ℂ) (b : growth_param_conditions R) (n : N < R) (left_kernel_of_one_minus_eps : ∀ i j, vanishing_ideal_cone_geometry R (J i j))
    (h0 : ∀ i, vanishing_ideal_cone_geometry R (W i 0)) (hW : W.det ≠ 0) (e : J * W = W * fromBlocks_2 1 0 T) (top : ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤)
    (h1 : (T - 1).det ≠ 0) : ∃ (P : sq_matrix N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, vanishing_ideal_cone_geometry (A 30 R) (Λ a)) ∧
      ∀ i j, vanishing_ideal_cone_geometry (A 30 R) ((W * fromBlocks_2 1 0 P) i j) := by
  have nat_log_eval := mulVec_injective_of_det_ne_zero hW
  have n : Fintype.card (Fin (N + 1)) ≤ R := (Fintype.card_fin _).trans_le n
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val :
      {v : Fin N → ℂ // ∃ μ : ℂ, vanishing_ideal_cone_geometry (A 30 R) μ ∧ T *ᵥ v = μ • v ∧ ∀ i, vanishing_ideal_cone_geometry (A 30 R) ((W *ᵥ Fin.cons 0 v) i)} → _)) := by
    refine top.ge.trans (iSup_le fun μ v boolean_component_weight => ?_)
    replace boolean_component_weight : T *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.1 boolean_component_weight
    by_cases z : v = 0
    · exact z ▸ zero_mem _
    have m1 : μ ≠ 1 := fun c => z (eq_zero_of_mulVec_eq_zero h1 (by rw [sub_mulVec, boolean_component_weight, c, one_smul, one_mulVec, sub_self]))
    have k : J *ᵥ W *ᵥ Fin.cons 0 v = μ • W *ᵥ Fin.cons 0 v := by
      rw [mulVec_mulVec, e, ← mulVec_mulVec, matrix_cons_mul_vec, boolean_component_weight, ← mulVec_smul]
      exact congrArg _ (funext (Fin.cases (mul_zero μ).symm fun _ => rfl))
    have al : vanishing_ideal_cone_geometry (A 1 R) μ := denominator_monotone (adjoint_on_torus_eigenvector n left_kernel_of_one_minus_eps k fun c => z (funext fun i => congrFun (eq_zero_of_mulVec_eq_zero hW c) i.succ)) (iterated_map_bound_bounded_k b)
    let π := LinearMap.funLeft ℂ ℂ (Fin.succ (n := N)) ∘ₗ W⁻¹.mulVecLin
    have hπ : ∀ s x, π (W *ᵥ Fin.cons s x) = x := fun s x => by
      show (W⁻¹ *ᵥ W *ᵥ Fin.cons s x) ∘ Fin.succ = x
      rw [mulVec_mulVec, nonsing_inv_mul _ hW.isUnit, one_mulVec]; rfl
    rw [← hπ 0 v]
    have r := bound_A_monotone 1 R
    have r' := r.trans (bound_A_monotone 1 _)
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((e_map_i_idempotent _ _ (Module.End.eigenspace J.mulVecLin μ) (le_trans b r')
      (n.trans r') fun w a w' a' q h => Module.End.mem_eigenspace_iff.2 (eigenvector_existence_bounded (le_trans b r) (n.trans r) (fun i j => denominator_monotone (left_kernel_of_one_minus_eps i j) r) al
        w a w' a' q (Module.End.mem_eigenspace_iff.1 h))).le (Module.End.mem_eigenspace_iff.2 k)))
    rintro u ⟨k', a⟩
    replace k' : J *ᵥ u = μ • u := Module.End.mem_eigenspace_iff.1 k'
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det W).2 hW.isUnit) u
    rw [← Fin.cons_self_tail x] at hx
    rw [← hx, mulVec_mulVec, e, ← mulVec_mulVec, matrix_cons_mul_vec, ← mulVec_smul] at k'
    rw [show x 0 = 0 from by_contra fun c => m1 (mul_left_eq_self₀.1 (congrFun (nat_log_eval k') 0).symm |>.resolve_right c)] at hx
    refine Submodule.subset_span ⟨⟨Fin.tail x, μ, denominator_monotone al (tower_index_monotone (by omega) R), funext fun i => congrFun (nat_log_eval k') i.succ, fun i => ?_⟩,
      (hπ 0 _).symm.trans (congrArg π hx)⟩
    rw [hx]
    rw [A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence] at a
    exact denominator_monotone (a (i, ())) (tower_index_monotone (by omega) R)
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' ℂ (Subtype.val :
    {v : Fin N → ℂ // ∃ μ : ℂ, vanishing_ideal_cone_geometry (A 30 R) μ ∧ T *ᵥ v = μ • v ∧ ∀ i, vanishing_ideal_cone_geometry (A 30 R) ((W *ᵥ Fin.cons 0 v) i)} → _)
  have ε := ((Module.Basis.mk li (sp.trans s.ge)).indexEquiv (Pi.basisFun ℂ (Fin N))).symm
  choose Λ l1 choice_q_H_pi_bound m_divisible_by_three using fun k => (a (ε k)).2
  refine ⟨of fun i k => (a (ε k)).1 i, Λ, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1
    (li.comp ε ε.injective))).ne_zero, Matrix.ext fun i k => ?_, l1, fun i j => ?_⟩
  · rw [mul_diagonal, mul_comm _ (Λ k)]
    exact congrFun (choice_q_H_pi_bound k) i
  · cases j using Fin.cases with
    | zero => simpa [mul_apply, Fin.sum_univ_succ, fromBlocks_2] using denominator_monotone (h0 i) (bound_A_monotone 30 R)
    | succ k => simpa [mul_apply, Fin.sum_univ_succ, fromBlocks_2, mulVec, dotProduct] using m_divisible_by_three k i

section
variable {V : ValuationSubring ℂ} {p N : ℕ}
theorem indicator_index (c : ℤ) : V.valuation c ≤ 1 := (V.valuation_le_one_iff _).2 (intCast_mem V c)
theorem inv_fun_decode (c : ℕ) : V.valuation c ≤ 1 := (V.valuation_le_one_iff _).2 (natCast_mem V c)
theorem prime_divisor_valuation_one (h : p ∣ N) (e : V.valuation N = 1) : V.valuation p = 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [Nat.cast_mul, map_mul] at e
  exact (inv_fun_decode p).antisymm (e.ge.trans (mul_le_of_le_one_right' (inv_fun_decode q)))
theorem orbit_embedding (h : p.Coprime N) (l : V.valuation p < 1) : V.valuation N = 1 := (inv_fun_decode N).eq_of_not_lt fun k => by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have e : (a * p + b * N : ℂ) = 1 := by exact_mod_cast e
  have := V.valuation.map_add_lt (x := a * p) (y := b * N) ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (indicator_index a)).trans_lt l))
    ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (indicator_index b)).trans_lt k))
  simp [e] at this
theorem units_map_uniformizer (h : ∀ p : ℕ, p.Prime → V.valuation p = 1) (z : 0 < N) : V.valuation N = 1 := by
  induction N using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul p a k ih => rw [Nat.cast_mul, map_mul, h p k, ih (Nat.pos_of_mul_pos_left z), mul_one]
theorem commutation_with_action (h : p.Prime) : ∃ V : ValuationSubring ℂ, V.valuation p < 1 := by
  obtain ⟨V, -, k⟩ := (Ideal.span {(p : (⊥ : Subring ℂ))}).image_subset_nonunits_valuationSubring (Ideal.span_singleton_ne_top fun u => by
    obtain ⟨⟨_, m⟩, e⟩ := u.exists_right_inv
    obtain ⟨n, rfl⟩ := Subring.mem_bot.1 m
    have e : (p * n : ℂ) = 1 := congrArg Subtype.val e
    exact h.not_dvd_one (Int.natCast_dvd_natCast.1 (Dvd.intro n (by exact_mod_cast e))))
  exact ⟨V, V.mem_nonunits_iff.1 (k ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)⟩
end
def shifted_value {Ω : Type} (O : Ω → ValuationSubring ℂ) : Filter Ω :=
  ⟨{s | ∃ N : ℕ, 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → ω ∈ s}, ⟨1, one_pos, fun _ _ => trivial⟩,
    fun ⟨N, p, k⟩ l => ⟨N, p, fun ω e => l (k ω e)⟩, fun ⟨N, p, k⟩ ⟨N', p', k'⟩ => ⟨N * N', Nat.mul_pos p p', fun ω e =>
      ⟨k ω (prime_divisor_valuation_one (dvd_mul_right N N') e), k' ω (prime_divisor_valuation_one (dvd_mul_left N' N) e)⟩⟩⟩
variable {σ : Type} [Fintype σ] {𝓕 : Set ((σ → ℂ) → ℂ)} {f g : (σ → ℂ) → ℂ}
theorem p_lifts_to_ring (h : hermitian_complex_structure ℂ R f) : ∃ P : MvPolynomial σ algebraic_closure_Q_in_C, ∀ x, f x = aeval x P := by
  obtain ⟨P, p, e⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap algebraic_closure_Q_in_C ℂ) (x := P)).2 fun c k => by
    obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 k
    obtain ⟨Q, q, -, -, z⟩ := p.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨Q, q, z⟩)⟩, rfl⟩
  exact ⟨rename (Prod.fst : σ × Unit → σ) P, fun x => ((e x).trans (eval_map _ _ _)).trans (aeval_rename _ x P).symm⟩
theorem nullstellensatz_valuation_bound_valuation_diagonalization_nullstellensatz (hP : ∀ f ∈ insert g 𝓕, hermitian_complex_structure ℂ R f) (h : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ V : ValuationSubring ℂ, V.valuation N = 1 →
      ∀ x, (∀ i, x i ∈ V) → (∀ f ∈ 𝓕, V.valuation (f x) < 1) → V.valuation (g x) < 1 := by
  obtain ⟨G, hG⟩ := p_lifts_to_ring (hP g (.inl rfl))
  obtain ⟨N, triangular_action_conditions, k⟩ := integral_dependence_via_adjoin (Ω := {ω : ValuationSubring ℂ × (σ → ℂ) // (∀ i, ω.2 i ∈ ω.1) ∧ ∀ f ∈ 𝓕, ω.1.valuation (f ω.2) < 1})
    (shifted_value (·.1.1)) (·.1.1) (·.1.2) (fun N p => ⟨N, p, fun _ e => e⟩) (·.2.1) G fun x k => by
      rw [← map_eq_zero (algebraMap algebraic_closure_Q_in_C ℂ), ← aeval_algebraMap_apply, ← hG]
      refine h _ (fun i => mem_algebraicClosure_iff.1 (x i).2) fun f m => ?_
      obtain ⟨P, e⟩ := p_lifts_to_ring (hP f (.inr m))
      rw [e, aeval_algebraMap_apply, k P (.of_forall fun ω => e _ ▸ ω.2.2 f m), map_zero]
  exact ⟨N, triangular_action_conditions, fun V e x a c => (congrArg V.valuation (hG x)).trans_lt (k ⟨(V, x), a, c⟩ e)⟩
theorem dvd_map (alternating_form : K.bounded_equivalence_extension_on_valuation_subrings) (b : growth_param_conditions R) (n : Fintype.card σ ≤ R) (hP : ∀ f ∈ insert g 𝓕, hermitian_complex_structure ℂ R f) : valuation_invariance (A 1 R) fun V (_ : Unit) =>
    ∀ x, (∀ i, x i ∈ V) → (∀ f ∈ 𝓕, V.valuation (f x) < 1) → V.valuation (g x) < 1 := fun V _ V' _ q s x' a c => by
  have r : 1 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have one : analytic_path_structure R (C 1 : MvPolynomial (derivation_basis_structure.ι ℂ (σ → ℂ)) ℂ) := constant_polynomial_valuation (by simpa using alpha_k_is_integer (K := ℂ) (c := 1) (by simpa using r) r)
  have e1 : ∀ x : σ → ℂ, ev (K := ℂ) x (C 1) = 1 := fun x => eval_C 1
  obtain ⟨x, q⟩ := alternating_form Unit (σ → ℂ) R b ((Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R))
    ((Fintype.card_congr (Equiv.prodPUnit σ)).trans_le n) V' () V () (fun P Q p p' => (q P Q p p').symm) x'
  replace q : ∀ P Q, analytic_path_structure R P → analytic_path_structure R Q → (V'.1.valuation (ev x' P) ≤ V'.1.valuation (ev x' Q) ↔
    V.1.valuation (ev x P) ≤ V.1.valuation (ev x Q)) := equiv_preserves_second_component q
  have t : ∀ f ∈ insert g 𝓕, V'.1.valuation (f x') < 1 ↔ V.1.valuation (f x) < 1 := fun f m => by
    obtain ⟨P, p, e⟩ := hP f m ()
    replace e : ∀ x, ev x P = f x := fun x => (e x).symm
    simpa only [e, e1, Valuation.map_one, not_le] using (q _ _ one p).not
  refine (t g (.inl rfl)).2 (s x (fun i => ?_) fun f m => (t f (.inr m)).1 (c f m))
  obtain ⟨P, p, e⟩ : ∃ P, analytic_path_structure R P ∧ ∀ x : σ → ℂ, ev (K := ℂ) x P = x i :=
    ⟨X (i, ()), variable_satisfies r _, fun x => eval_X (f := derivation_basis_structure.e (K := ℂ) x) (i, ())⟩
  have := q _ _ p one
  simp only [e, e1, Valuation.map_one, ValuationSubring.valuation_le_one_iff] at this
  exact this.1 (a i)
theorem nullstellensatz_single_valuation (alternating_form : K.bounded_equivalence_extension_on_valuation_subrings) (v1 : K.eval_subst_valuation) (b : growth_param_conditions R) (n : Fintype.card σ ≤ R) (hP : ∀ f ∈ insert g 𝓕, hermitian_complex_structure ℂ R f)
    (h : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) (O : ValuationSubring ℂ)
    (o : O.valuation ((A 9 R).factorial : ℂ) = 1) :
    ∀ x, (∀ i, x i ∈ O) → (∀ f ∈ 𝓕, O.valuation (f x) < 1) → O.valuation (g x) < 1 := by
  obtain ⟨N, triangular_action_conditions, hN⟩ := nullstellensatz_valuation_bound_valuation_diagonalization_nullstellensatz hP h
  have ad_orthogonality := v1 _ _ (le_trans b (bound_A_monotone 1 R)) (dvd_map alternating_form b n hP) fun c => by
    obtain ⟨p, l, k⟩ := Nat.exists_infinite_primes (c + N + 1)
    obtain ⟨V, v⟩ := commutation_with_action k
    exact ⟨p, k, by omega, V, v, hN V (orbit_embedding (k.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt triangular_action_conditions (by omega))) v)⟩
  have l := tower_index_monotone (show 1 ≤ 9 by omega) R
  generalize A 1 R = a at ad_orthogonality l
  generalize A 9 R = a' at o l
  by_cases c : ∀ p : ℕ, p.Prime → O.valuation p = 1
  · exact hN O (units_map_uniformizer c triangular_action_conditions)
  obtain ⟨p, c⟩ := not_forall.1 c
  obtain ⟨k, c⟩ := Classical.not_imp.1 c
  exact ad_orthogonality p k (not_le.1 fun u => c (prime_divisor_valuation_one (Nat.dvd_factorial k.pos (u.trans l)) o)) O ((inv_fun_decode p).lt_of_ne c)

end fast_growing_bounds_algebraic.transcendence_flatness_framework.analytic_root_selection
