module

public import Proofs.diophantine_approximation_stability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem is_zmod_reduction (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  show ((((E.w.basis_poly_term 1).repr (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  have h : additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (X o) = (E.w.basis_poly_term 1).equivFun.symm (fun c => ((X o c).val : ℤ)) := by
    simp [additive_combinatorics_sieve.Field.lift_vec_to_O, Module.Basis.equivFun_symm_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, Int.cast_natCast]

private theorem r_le_ceil_Z_pow5 (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    hr.trans ((pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

private theorem pow_mul_eq_top (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) :
    E.P ^ r * E.complement_power r = E.top := by
  unfold main_structure_spectral_character_approximation.complement_power main_structure_spectral_character_approximation.top
  rw [← pow_add, Nat.add_sub_cancel' (r_le_ceil_Z_pow5 E hr)]

private def slice_function (m n N : ℕ) (x : ZMod m × ZMod n) : ZMod N := ((x.1.val + m * x.2.val : ℕ) : ZMod N)

private theorem crt_bijective_crt_combining_and_approximation_framework {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    Function.Bijective (slice_function m n N) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun z => ?_, ?_⟩
  · refine ⟨(((z.val : ℕ) : ZMod m), ((z.val / m : ℕ) : ZMod n)), ?_⟩
    have hz : z.val < N := ZMod.val_lt z
    have hq : z.val / m < n := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))]
      rw [mul_comm] at h
      omega
    simp only [slice_function, ZMod.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_add_div, ZMod.natCast_zmod_val]
  · simp [ZMod.card, h]

private def crt_equiv_crt_independence_combination {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    ZMod m × ZMod n ≃ ZMod N :=
  Equiv.ofBijective _ (crt_bijective_crt_combining_and_approximation_framework h)

private def pair_equiv_of_factorization (D : Type) {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    vec_mod_q D m × vec_mod_q D n ≃ vec_mod_q D N where
  toFun x := fun j => crt_equiv_crt_independence_combination h (x.1 j, x.2 j)
  invFun z := (fun j => ((crt_equiv_crt_independence_combination h).symm (z j)).1, fun j => ((crt_equiv_crt_independence_combination h).symm (z j)).2)
  left_inv x := by
    ext j <;> simp
  right_inv z := by
    funext j
    simp

private theorem is_identity (E : main_structure_spectral_character_approximation L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) :
    E.lift_to_power r Ê = Ê := by
  funext o j
  rw [is_zmod_reduction, ZMod.natCast_zmod_val]

private theorem expansion_crt_combining_and_approximation_framework (E : main_structure_spectral_character_approximation L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r))
    (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (h : E.P ^ r * E.complement_power r = E.top) :
    E.lift_mod_n r Ê H E.top = fun ω => pair_equiv_of_factorization E.w.D h (Ê ω, H ω) := by
  funext ω j
  show (((E.lift_to_power r Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod E.top) = _
  rw [is_identity]
  rfl

theorem absorption_crt_combining_and_approximation_framework : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (r : ℕ) (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (H₁ H₂ : product_finite_type → vec_mod_q E.w.D (E.complement_power r)), (r : ℝ) ≤ E.Z ^ 3 →
      E.lift_top_mod_p_pow_r r (E.lift_mod_n r Ê H₁ E.top) H₂ = E.lift_mod_n r Ê H₂ E.top := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (r_le_ceil_Z_pow5 E hr)
  have key : ∀ o j, E.lift_to_power r (E.lift_mod_n r Ê H₁ E.top) o j = Ê o j := by
    intro o j
    rw [is_zmod_reduction]
    show ((((((E.lift_to_power r Ê o j).val + E.P ^ r * (H₁ o j).val : ℕ) : ZMod E.top)).val : ℕ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_natCast, (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd),
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, is_identity]
  funext o j
  show (((E.lift_to_power r (E.lift_mod_n r Ê H₁ E.top) o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top) =
    (((E.lift_to_power r Ê o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top)
  rw [key, is_identity]

theorem preservation_triple : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (r : ℕ) (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (H₁ H₂ : product_finite_type → vec_mod_q E.w.D (E.complement_power r)), (r : ℝ) ≤ E.Z ^ 3 →
      uniform_random_variable (fun ω => (Ê ω, H₁ ω, H₂ ω)) → uniform_random_variable (fun ω => (E.lift_mod_n r Ê H₁ E.top ω, H₂ ω)) := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := pow_mul_eq_top E hr
  rw [expansion_crt_combining_and_approximation_framework E r Ê H₁ h]
  let e : vec_mod_q E.w.D (E.P ^ r) × vec_mod_q E.w.D (E.complement_power r) × vec_mod_q E.w.D (E.complement_power r) ≃
      vec_mod_q E.w.D E.top × vec_mod_q E.w.D (E.complement_power r) :=
    { toFun := fun x => (pair_equiv_of_factorization E.w.D h (x.1, x.2.1), x.2.2)
      invFun := fun y => (((pair_equiv_of_factorization E.w.D h).symm y.1).1, ((pair_equiv_of_factorization E.w.D h).symm y.1).2, y.2)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  exact independent_family_measure.indep_equiv_map hU e

theorem preservation_pair : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (r : ℕ) (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)), (r : ℝ) ≤ E.Z ^ 3 →
      uniform_random_variable (fun ω => (Ê ω, H ω)) → uniform_random_variable (E.lift_mod_n r Ê H E.top) := by
  refine ⟨0, fun E _ r Ê H hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := pow_mul_eq_top E hr
  rw [expansion_crt_combining_and_approximation_framework E r Ê H h]
  exact independent_family_measure.indep_equiv_map hU (pair_equiv_of_factorization E.w.D h)

theorem projections {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] {A : product_finite_type → α} {B C : product_finite_type → β}
    {D : product_finite_type → δ} (h : uniform_random_variable (fun ω => (A ω, B ω, C ω, D ω))) :
    uniform_random_variable (fun ω => ((A ω, B ω, C ω), D ω)) ∧ uniform_random_variable (fun ω => (A ω, B ω, C ω)) ∧
      uniform_random_variable (fun ω => (A ω, B ω)) ∧ uniform_random_variable (fun ω => (A ω, C ω)) ∧ uniform_random_variable D := by
  let e₁ : α × β × β × δ ≃ (α × β × β) × δ :=
    ⟨fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₂ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2)), fun y => (y.1.1, y.1.2, y.2.1, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₃ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)), fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  have h₁ : uniform_random_variable (fun ω => ((A ω, B ω, C ω), D ω)) := independent_family_measure.indep_equiv_map h e₁
  have h₂ : uniform_random_variable (fun ω => ((A ω, B ω), (C ω, D ω))) := independent_family_measure.indep_equiv_map h e₂
  have h₃ : uniform_random_variable (fun ω => ((A ω, C ω), (B ω, D ω))) := independent_family_measure.indep_equiv_map h e₃
  exact ⟨h₁, independent_family_measure.indep_fst (E' := D) h₁, independent_family_measure.indep_fst (E' := fun ω => (C ω, D ω)) h₂,
    independent_family_measure.indep_fst (E' := fun ω => (B ω, D ω)) h₃,
    independent_family_measure.pair_independent_snd (E := fun ω => (A ω, B ω, C ω)) h₁⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework

end
