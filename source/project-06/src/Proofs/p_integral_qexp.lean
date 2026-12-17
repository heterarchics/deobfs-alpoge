module

public import Proofs.modular_j_derivatives

@[expose] public section

open valuation_height_bounds_3 diophantine_approximation_height_bounds UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open Function.Periodic ModularForm
open scoped MatrixGroups Classical Manifold

namespace modular_forms_core.B
noncomputable section
variable {p A : ℕ} {f : ℍ → ℂ} {τ : ℍ} {O : ValuationSubring ℂ}

def p_integrality_and_qexp_condition (O : ValuationSubring ℂ) (p A : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ g : SL(2, ℤ), (subgroup_map p g.1 = 1 → ∀ τ, f (g • τ) = f τ) ∧
    ∃ β, (∀ e, β e ∈ O) ∧ qparam_expansion_property p A (fun τ => f (g • τ)) β

theorem p_integrality_and_qexp_condition.relation_sum_backward (h : p_integrality_and_qexp_condition O p A f) : MDiff f := by
  obtain ⟨β, -, e⟩ := (h 1).2
  simpa only [one_smul] using e.1

theorem p_integrality_and_qexp_condition.shift_deriv (hp : 0 < p) (h : p_integrality_and_qexp_condition O p A f) (ν : ℕ) : p_integrality_and_qexp_condition O p (A + ν * p) ((weighted_j_derivative p)^[ν] f) := by
  obtain ⟨c, hc⟩ := integer_coefficient_representation_of_j_invariant hp
  induction ν with
  | zero => simpa using h
  | succ ν ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]
    intro g
    obtain ⟨a, β, b, e⟩ := ih g
    refine ⟨fun r τ => (congrFun (operator_commutes_with_sl2_action hp ih.relation_sum_backward g) τ).symm.trans (by rw [funext (a r)]), 
      base_parameter_b c (A + ν * p) β,
      fun n => sum_mem fun i _ => mul_mem (mul_mem (sub_mem (natCast_mem _ _) (natCast_mem _ _)) (b i))
        (intCast_mem _ _), ?_⟩
    rw [← operator_commutes_with_sl2_action hp ih.relation_sum_backward g]
    exact shift_congruence_parameter hp hc e

theorem p_integrality_and_qexp_condition.val (hp : 0 < p) (h : p_integrality_and_qexp_condition O p A f) {a : ℕ} (ha : A ≤ a * p) {s : ℂ} (s1 : s ∈ O)
    (s2 : s * modular_j_invariant_ratio τ ∈ O) : s ^ a * f τ ∈ O := by
  have : NeZero p := ⟨hp.ne'⟩
  let T := Set.range fun (g : SL(2, ℤ)) (τ : ℍ) => f (g • τ)
  have m : ∀ i : T, ∃ g : SL(2, ℤ), (fun τ => f (g • τ)) = i.1 := fun i => i.2
  choose q hq using m
  have : Finite T := Finite.of_injective (fun i => subgroup_map p (q i).1) fun i i' e => Subtype.ext (by
    rw [← hq i, ← hq i']
    funext τ
    have r : subgroup_map p (q i * (q i')⁻¹).1 = 1 := by
      refine (H.cast_zmod_mul p (q i).1 (q i')⁻¹.1).trans (((congrArg (· * _) e).trans
        (H.cast_zmod_mul p (q i').1 (q i')⁻¹.1).symm).trans ?_)
      exact (congrArg (fun g : SL(2, ℤ) => subgroup_map p g.1) (mul_inv_cancel (q i'))).trans
        (Matrix.map_one _ Int.cast_zero Int.cast_one)
    rw [← (h _).1 r (q i' • τ), mul_smul, inv_smul_smul])
  have := Fintype.ofFinite T
  let t : SL(2, ℤ) → T → T := fun γ i => ⟨fun τ => i.1 (γ • τ), q i * γ, by simp only [← hq i, mul_smul]⟩
  choose β b e using fun i : T => (h (q i)).2
  have S := vector_q_expansion_conjecture_valuation_height_bounds_5_2 O ⊤ T Subtype.val p A (fun i n => ⟨β i n, b i n⟩) hp
    (fun γ => ⟨⟨t γ, t γ⁻¹, fun i => Subtype.ext (by simp [t]), fun i => Subtype.ext (by simp [t])⟩,
      fun _ _ => rfl⟩) (fun _ _ => trivial) fun i τ => hq i ▸ (e i).2 τ
  generalize hM : (Finset.univ.val.map fun i : T => i.1 τ) = M
  have mm : f τ ∈ M := hM ▸ Multiset.mem_map.2 ⟨⟨_, 1, rfl⟩, Finset.mem_univ _, by simp⟩
  have k : ∀ k, (M.map (s ^ a • ·)).esymm k ∈ O := fun k => by
    obtain ⟨P, d, -, e⟩ := S k
    rw [← Multiset.pow_smul_esymm, ← hM, e, Polynomial.aeval_eq_sum_range' (n := a * k + 1)
      (Nat.lt_succ_of_le (d.trans (Nat.div_le_of_le_mul (by nlinarith)))), ← pow_mul, smul_eq_mul,
      Finset.mul_sum]
    refine sum_mem fun i hi => ?_
    rw [← pow_sub_mul_pow s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), Algebra.smul_def, mul_assoc,
      mul_left_comm (s ^ i), ← mul_pow]
    exact mul_mem (pow_mem s1 _) (mul_mem (P.coeff i).2 (pow_mem s2 _))
  have deg_lex_monomial_order := Polynomial.monic_multisetProd_X_sub_C (M.map (s ^ a • ·))
  obtain ⟨Q, q_bracket_bound, -, pm_identity⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap O ℂ)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      by_cases l : n ≤ (M.map (s ^ a • ·)).card
      · rw [Multiset.prod_X_sub_C_coeff _ l]
        exact ⟨⟨_, mul_mem (pow_mem (neg_mem (one_mem O)) _) (k _)⟩, rfl⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
        exact ⟨0, rfl⟩) deg_lex_monomial_order
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O (s ^ a * f τ) from ⟨Q, pm_identity, by
    rw [← Polynomial.eval_map, q_bracket_bound]
    exact (Polynomial.mem_roots deg_lex_monomial_order.ne_zero).1 (by
      rw [Polynomial.roots_multiset_prod_X_sub_C]; exact Multiset.mem_map_of_mem _ mm)⟩)
  exact hy ▸ y.2

theorem qexp_linear_combination {κ : Type} [Fintype κ] (c : κ → ℂ) {b : κ → ℍ → ℂ} {β : κ → ℕ → ℂ}
    (h : ∀ k, qparam_expansion_property p A (b k) (β k)) :
    qparam_expansion_property p A (fun τ => ∑ k, c k * b k τ) fun e => ∑ k, c k * β k e :=
  ⟨UpperHalfPlane.mdifferentiable_iff.2 (DifferentiableOn.fun_sum fun k _ =>
    (UpperHalfPlane.mdifferentiable_iff.1 (h k).1).const_mul (c k)), fun τ => by
    convert hasSum_sum fun k (_ : k ∈ Finset.univ) => ((h k).2 τ).mul_left (c k) using 1
    · funext n; simp only [Finset.sum_mul, mul_assoc]
    · simp only [Finset.mul_sum, mul_left_comm]⟩

theorem qexp_determines_function {f' : ℍ → ℂ} {β} (h : qparam_expansion_property p A f β) (h' : qparam_expansion_property p A f' β) : f = f' :=
  funext fun τ => mul_left_cancel₀ (pow_ne_zero A (Complex.exp_ne_zero _)) ((h.2 τ).unique (h'.2 τ))

variable [hp : Fact p.Prime]

theorem elements_in_valuation_subring (O : ValuationSubring ℂ) (x : teichmuller_ring p) : (x : ℂ) ∈ O := by
  refine (Subring.closure_le (t := O.toSubring)).2 ?_ x.2
  rintro _ rfl
  have e : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1 + 1) = 1 := by
    rw [Nat.sub_add_cancel hp.out.pos, ← AddChar.map_nsmul_eq_pow]; simp
  refine (O.mem_or_inv_mem _).elim id fun h => ?_
  have := pow_mem h (p - 1)
  rwa [inv_pow, ← eq_inv_of_mul_eq_one_right ((pow_succ _ _).symm.trans e)] at this

theorem galois_action_on_qexp_system {κ : Type} [Finite κ] {b : κ → ℍ → ℂ} {β : κ → ℕ → teichmuller_ring p}
    (ex : ∀ k, qparam_expansion_property p A (b k) fun e => β k e)
    (perm_cond_apply : ∀ (g : SL(2, ℤ)) k, ∃ k', ∀ τ, b k (g • τ) = b k' τ) (σ : ℂ ≃+* ℂ)
    (σ' : teichmuller_ring p ≃+* teichmuller_ring p) (hσ : ∀ x : teichmuller_ring p, σ x = σ' x) (u : κ → κ)
    (hu : ∀ k e, σ' (β k e) = β (u k) e) (τ : ℍ) :
    ∃ τ', modular_j_invariant_ratio τ' = σ (modular_j_invariant_ratio τ) ∧ ∀ k, σ (b k τ) = b (u k) τ' := by
  have hb : ∀ i j, b i = b j ↔ β i = β j := fun i j => ⟨fun h => funext fun k =>
    Subtype.ext (congrFun ((ex i).unique_2 (h ▸ ex j)) k), fun h => qexp_determines_function (ex i) (h ▸ ex j)⟩
  have m : ∀ a : Set.range b, ∃ i, b i = a.1 := fun a => a.2
  choose x hx using m
  let act : MulAction SL(2, ℤ) (Set.range b) :=
    { smul := fun g a => ⟨fun τ => a.1 (g⁻¹ • τ), (perm_cond_apply g⁻¹ (x a)).imp fun i h => funext fun τ => by
        rw [← h, hx]⟩
      one_smul := fun a => Subtype.ext (funext fun τ => congrArg a.1 (by rw [inv_one, one_smul]))
      mul_smul := fun g h a => Subtype.ext (funext fun τ => congrArg a.1 (by
        rw [_root_.mul_inv_rev, mul_smul])) }
  have hb' : ∀ i j, b (u i) = b (u j) ↔ b i = b j := fun i j => by
    simp only [hb, funext_iff (f := β _), ← hu, EmbeddingLike.apply_eq_iff_eq]
  let l := Equiv.ofBijective (fun a : Set.range b => (⟨_, u (x a), rfl⟩ : Set.range b))
    (Finite.injective_iff_bijective.1 fun a a' h => Subtype.ext (by
      rw [← hx a, ← hx a', ← hb']; exact congrArg Subtype.val h))
  obtain ⟨τ', e⟩ := j_function_surjective_valuation_height_bounds_5 (σ (modular_j_invariant_ratio τ))
  obtain ⟨g, hg⟩ := exists_sl2z_realizing_sigma symmetric_function_factorization_holds j_invariant_six_properties_conjunction.2.2.2.2.1 Subtype.val
    (fun a : Set.range b => β (x a)) A (fun a => hx a ▸ ex (x a))
    (fun g a τ => congrArg a.1 (inv_smul_smul g τ)) σ'.symm l.symm (fun a k => by
      obtain ⟨a, rfl⟩ := l.surjective a
      rw [l.symm_apply_apply, σ'.symm_apply_eq, hu]
      exact congrFun ((hb _ _).1 (hx (l a))) k) ⊤ (fun _ _ => trivial)
    (σ.symm.toRingHom.comp (Subfield.subtype ⊤)) (fun z hz => σ.symm_apply_eq.2 (by
      rw [hσ, σ'.apply_symm_apply]; rfl)) τ' τ (fun _ => trivial) trivial (σ.eq_symm_apply.2 e.symm)
  refine ⟨g⁻¹ • τ', (j_invariant_sl2z_invariance_valuation_height_bounds_5_2 _ _).trans e, fun k => ?_⟩
  have := hg (l ⟨_, k, rfl⟩)
  rw [l.symm_apply_apply] at this
  exact (σ.symm_apply_eq.1 this).symm.trans (congrFun ((hb' _ _).2 (hx ⟨_, k, rfl⟩)) _)

theorem galois_action_iterated_theta {κ : Type} [Finite κ] {b : κ → ℍ → ℂ} {β : κ → ℕ → teichmuller_ring p}
    (ex : ∀ k, qparam_expansion_property p A (b k) fun e => β k e)
    (perm_cond_apply : ∀ (g : SL(2, ℤ)) k, ∃ k', ∀ τ, b k (g • τ) = b k' τ) (σ : ℂ ≃+* ℂ)
    (σ' : teichmuller_ring p ≃+* teichmuller_ring p) (hσ : ∀ x : teichmuller_ring p, σ x = σ' x) (u : κ → κ)
    (hu : ∀ k e, σ' (β k e) = β (u k) e) (τ : ℍ) (μ : ℕ) :
    ∃ τ', modular_j_invariant_ratio τ' = σ (modular_j_invariant_ratio τ) ∧ ∀ ν ≤ μ, ∀ k, σ ((weighted_j_derivative p)^[ν] (b k) τ) = (weighted_j_derivative p)^[ν] (b (u k)) τ' := by
  have p0 := hp.out.pos
  obtain ⟨c, hc⟩ := integer_coefficient_representation_of_j_invariant p0
  have a : ∀ ν, ∃ β : κ → ℕ → teichmuller_ring p, (∀ k, qparam_expansion_property p (A + ν * p) ((weighted_j_derivative p)^[ν] (b k))
      fun e => β k e) ∧ ∀ k e, σ' (β k e) = β (u k) e := by
    intro ν
    induction ν with
    | zero => exact ⟨β, by simpa using ex, hu⟩
    | succ ν ih =>
      obtain ⟨β, ex, hu⟩ := ih
      refine ⟨fun k => base_parameter_b c (A + ν * p) (β k), fun k => ?_, fun k e => by
        simp only [base_parameter_b, map_sum, map_mul, map_sub, map_natCast, map_intCast, hu]⟩
      rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]
      convert shift_congruence_parameter p0 hc (ex k) using 2
      simp only [base_parameter_b]
      push_cast
      rfl
  choose γ g1 g2 using a
  obtain ⟨τ', e, h⟩ := galois_action_on_qexp_system (κ := Fin (μ + 1) × κ) (A := A + μ * p) (b := fun z => (weighted_j_derivative p)^[z.1] (b z.2))
    (β := fun z n => if (μ - z.1) * p ≤ n then γ z.1 z.2 (n - (μ - z.1) * p) else 0) (fun z => by
      convert (g1 z.1 z.2).shift ((μ - z.1) * p) using 1
      · rw [add_assoc, ← add_mul, Nat.add_sub_cancel' z.1.is_le]
      · funext n; split_ifs <;> rfl)
    (fun g z => (perm_cond_apply g z.2).elim fun k' h => ⟨(z.1, k'), fun τ =>
      (congrFun (iterate_operator_commutes_with_sl2 p0 (ex z.2).1 g z.1) τ).symm.trans (by rw [funext h])⟩) σ σ' hσ
    (fun z => (z.1, u z.2)) (fun z e => by split_ifs <;> simp [g2]) τ
  exact ⟨τ', e, fun ν l k => h (⟨ν, by omega⟩, k)⟩

variable {i y N r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → teichmuller_ring p}
  {m : Sub p → Fin r → Fin r → teichmuller_ring p} {R : Sub p → ℍ → ℍ → ℂ} {U : Sub p}

theorem preserves_p_integrality_derivatives (c : local_data_structure_local_embedding_approximation_2 i U) (g h : SL(2, ℤ)) : local_data_structure_local_embedding_approximation_2 i (map_scalar_mult (subgroup_map p g.1) (subgroup_map p h.1) U) :=
  H.change_of_basis_preserves_property (by simp [H.reduction_mod_N_preserves_det]) (by simp [H.reduction_mod_N_preserves_det]) c

theorem solve_linear_system_for_f (n0 : 0 < n) {M : Fin r → Fin r → ℂ} {x : Fin r → ℂ} {b : Fin r → ℍ → ℂ}
    (h : ∀ t, n * f t = ∑ k, ∑ k', M k k' * x k * b k' t) :
    f = fun t => ∑ k', ((n : ℂ)⁻¹ * ∑ k, M k k' * x k) * b k' t := by
  funext t
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast n0.ne'), h, Finset.sum_comm]
  simp only [mul_assoc]

theorem mdiff_of_core_data (C : Core i N A r b β n m R) (c : local_data_structure_local_embedding_approximation_2 i U) (τ : ℍ) : MDiff (R U τ) := by
  rw [solve_linear_system_for_f C.pos.2 fun t => C.tensor U τ t c]
  exact (qexp_linear_combination _ C.expansion).1

theorem power_mul_preserves_property (C : Core i N A r b β n m R) (c : local_data_structure_local_embedding_approximation_2 i U) {a : ℕ} (ha : A ≤ a * p) {s : ℂ} (s1 : s ∈ O)
    (s2 : s * modular_j_invariant_ratio τ ∈ O) : p_integrality_and_qexp_condition O p A fun t => s ^ a * R U τ t := by
  let γ : Sub p → ℕ → ℍ → ℂ := fun U e τ => ∑ k', ((n : ℂ)⁻¹ * ∑ k, m U k k' * b k τ) * β k' e
  have e2 : ∀ U τ, local_data_structure_local_embedding_approximation_2 i U → qparam_expansion_property p A (R U τ) fun e => γ U e τ := fun U τ c => by
    rw [solve_linear_system_for_f C.pos.2 fun t => C.tensor U τ t c]
    exact qexp_linear_combination _ C.expansion
  have e1 : ∀ U e, γ U e = fun τ => ∑ k, ((n : ℂ)⁻¹ * ∑ k', (m U k k' : ℂ) * β k' e) * b k τ := fun U e => by
    funext τ
    simp only [γ, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (by congr! 2; ring)
  have lv : ∀ U e, local_data_structure_local_embedding_approximation_2 i U → p_integrality_and_qexp_condition O p A (γ U e) := fun U e c g => by
    refine ⟨fun l τ => by simp only [γ, C.level g _ l], ?_⟩
    have c' := preserves_p_integrality_derivatives c 1 g
    rw [show (fun τ => γ U e (g • τ)) = γ _ e from funext fun τ => congrFun ((e2 U _ c).unique_2 (by
      convert e2 _ τ c' using 1
      funext t
      rw [← C.isometry_equivariance_of_bilinear_form U 1 g τ t c, one_smul])) e, e1]
    refine ⟨_, fun e' => ?_, qexp_linear_combination _ C.expansion⟩
    obtain ⟨z, hz⟩ := C.integral _ c' e' e
    convert elements_in_valuation_subring O z using 1
    have := congrArg Subtype.val hz
    push_cast at this
    simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast C.pos.2.ne'), ← this]
    congr! 2; ring
  intro g
  have c' := preserves_p_integrality_derivatives c g⁻¹ 1
  refine ⟨fun l t => by rw [solve_linear_system_for_f C.pos.2 fun t => C.tensor U τ t c]; simp only [C.level g _ l],
    fun e => s ^ a * γ _ e τ, fun e => (lv _ e c').val hp.out.pos ha s1 s2, ?_⟩
  have := qexp_linear_combination (κ := Unit) (fun _ => s ^ a) fun _ => e2 _ τ c'
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  convert this using 3 with t
  rw [← one_smul SL(2, ℤ) τ, ← C.isometry_equivariance_of_bilinear_form U g⁻¹ 1 τ _ c, inv_smul_smul, one_smul]

theorem cross_entropy_sum (C : Lift i y N A r b β n m R) (c : local_data_structure_local_embedding_approximation_2 i U) (h_prime_lower_bound : 37 ≤ p) {τ₀ : ℍ} (j : j_invariant_shifted_product τ₀ ≠ 0) {μ : ℕ} {ξ : ℂ}
    (e : (weighted_j_derivative p)^[μ] (R U τ) τ₀ = μ.factorial * ξ) (h_k_witness : ξ ≠ 0) (z : ∀ ν < μ, (weighted_j_derivative p)^[ν] (R U τ) τ₀ = 0)
    (σ : ℂ ≃+* ℂ) : log ‖σ ξ‖ ≤
      2 * 10 ^ 35 * (μ + N) * (log⁺ ‖σ (modular_j_invariant_ratio τ)‖ + log⁺ ‖σ (modular_j_invariant_ratio τ₀)‖ + log p ^ 3) := by
  obtain ⟨σ', hσ⟩ := cyclotomic_embedding_extends (p := p) ⊤ (fun _ _ => trivial)
    (σ.toRingHom.comp (Subfield.subtype ⊤))
  have hσ' : ∀ x : teichmuller_ring p, σ x = σ' x := fun x => hσ x.1 x.2
  obtain ⟨u, hu, t⟩ := C.twist σ'
  obtain ⟨U', c', t⟩ := t U c
  obtain ⟨τ', a1, a2⟩ := galois_action_on_qexp_system C.expansion C.equiv_index σ σ' hσ' u hu τ
  obtain ⟨τ₁, exponential_size_bound, product_le_exponential⟩ := galois_action_iterated_theta C.expansion C.equiv_index σ σ' hσ' u hu τ₀ μ
  obtain ⟨g, fd⟩ := ModularGroup.exists_smul_mem_fd τ₁
  have c'' := preserves_p_integrality_derivatives c' g 1
  have d := mdiff_of_core_data C.toCore c'' τ'
  have k : ∀ ν ≤ μ, (weighted_j_derivative p)^[ν] (R (map_scalar_mult (subgroup_map p g.1) (subgroup_map p (1 : SL(2, ℤ)).1) U') τ') (g • τ₁) =
      σ ((weighted_j_derivative p)^[ν] (R U τ) τ₀) := fun ν l => by
    rw [← congrFun (iterate_operator_commutes_with_sl2 hp.out.pos d g ν) τ₁, funext fun t => C.isometry_equivariance_of_bilinear_form U' g 1 τ' t c', one_smul,
      solve_linear_system_for_f (f := R U' τ') C.pos.2 (t τ'), solve_linear_system_for_f C.pos.2 fun t => C.tensor U τ t c,
      iterate_operator_linear _ fun k => (C.expansion _).1, iterate_operator_linear _ fun k => (C.expansion _).1]
    simp only [map_sum, map_mul, map_inv₀, map_natCast, hσ', a2, product_le_exponential ν l]
  obtain ⟨μ', o, -⟩ := C.order _ τ' (g • τ₁) c''
  have := iterated_derivative_log_bound hp.out.pos d fd o (by
      rw [sl2_invariant, j_invariant_shifted_product, exponential_size_bound, ← map_ofNat σ, ← map_sub, ← map_mul]; exact (map_ne_zero σ).2 j)
    (ξ := σ ξ) (by rw [k μ le_rfl, e, map_mul, map_natCast]) ((map_ne_zero σ).2 h_k_witness)
    (fun ν l => by rw [k ν l.le, z ν l, map_zero]) (K := 10 ^ 30 * N) (l := log⁺ ‖modular_j_invariant_ratio τ'‖ + log p ^ 3)
    (by positivity) fun t => (C.size _ τ' t c'').trans (le_of_eq (by ring))
  rw [j_invariant_sl2z_invariance_valuation_height_bounds_5_2, a1, exponential_size_bound] at this
  have l1 : 1 ≤ log p := by
    rw [le_log_iff_exp_le (by positivity)]
    have : (37 : ℝ) ≤ p := by exact_mod_cast h_prime_lower_bound
    linarith [exp_one_lt_d9]
  have q_times_H1_times_exp_le_H1_pi := le_self_pow₀ l1 three_ne_zero
  have x1 := posLog_nonneg (x := ‖σ (modular_j_invariant_ratio τ)‖)
  have C0prime_lower_bound := posLog_nonneg (x := ‖σ (modular_j_invariant_ratio τ₀)‖)
  rw [mul_right_comm, mul_add, mul_comm _ (μ : ℝ)]
  refine this.trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith) μ.cast_nonneg) ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) N.cast_nonneg

end
end modular_forms_core.B
