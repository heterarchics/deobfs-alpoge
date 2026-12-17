import Proofs.normalized_log_height
import Proofs.homogeneous_ideal_powers
import Proofs.pairing_height_structure

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.T
open height_chain_conjectures.K
open E291425 (dual_algebraic_closure_Q)
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finsupp_zmod_p K N)}

def polynomially_bounded_transcendence_valuation_bounds (φ : ℕ → ℕ) : Prop := ∃ c, ∀ e, 2 ≤ e → φ e ≤ e ^ c
namespace polynomially_bounded_transcendence_valuation_bounds
variable {φ ψ : ℕ → ℕ}
theorem const (a : ℕ) : polynomially_bounded_transcendence_valuation_bounds fun _ => a := ⟨a, fun _ h => (Nat.lt_pow_self h).le⟩
theorem identity_is_polynomial_growth : polynomially_bounded_transcendence_valuation_bounds fun e => e := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul : polynomially_bounded_transcendence_valuation_bounds φ → polynomially_bounded_transcendence_valuation_bounds ψ → polynomially_bounded_transcendence_valuation_bounds fun e => φ e * ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ =>
  ⟨a + b, fun e c => pow_add e a b ▸ Nat.mul_le_mul (h e c) (h' e c)⟩
theorem pow (n : ℕ) : polynomially_bounded_transcendence_valuation_bounds φ → polynomially_bounded_transcendence_valuation_bounds fun e => φ e ^ n := fun ⟨a, h⟩ =>
  ⟨a * n, fun e c => pow_mul e a n ▸ Nat.pow_le_pow_left (h e c) n⟩
theorem add : polynomially_bounded_transcendence_valuation_bounds φ → polynomially_bounded_transcendence_valuation_bounds ψ → polynomially_bounded_transcendence_valuation_bounds fun e => φ e + ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b + 1, fun e c => by
  have := (h e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (h' e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (e ^ (a + b)) c
  rw [pow_succ]; beta_reduce; omega⟩
end polynomially_bounded_transcendence_valuation_bounds

def rat_seq_from_element (x : finsupp_zmod_p K N) : Fin N → K := fun l => x l.succ / x 0
theorem normalize_first_coord {x : finsupp_zmod_p K N} (h : x 0 ≠ 0) : cons_one_prefix (rat_seq_from_element x) = (x 0)⁻¹ • x :=
  funext (Fin.cases (inv_mul_cancel₀ h).symm fun _ => div_eq_inv_mul _ _)
theorem normalize_commutes_with_ring_hom (s : K →+* L) (a : Fin N → K) : cons_one_prefix (s ∘ a) = s ∘ cons_one_prefix a := funext (Fin.cases (map_one s).symm fun _ => rfl)
theorem normalize_projective_commutes_with_ring_hom (s : K →+* L) (x : finsupp_zmod_p K N) : rat_seq_from_element (s ∘ x) = s ∘ rat_seq_from_element x := funext fun _ => (map_div₀ s _ _).symm
theorem normalize_projective_invariant_under_scaling {c : K} (h : c ≠ 0) (x : finsupp_zmod_p K N) : rat_seq_from_element (c • x) = rat_seq_from_element x := funext fun _ => mul_div_mul_left _ _ h
theorem normalize_never_zero (a : Fin N → K) : cons_one_prefix a ≠ 0 := fun z => one_ne_zero (congrFun z 0)
theorem exists_homogeneous_dehomogenization [CharZero K] {A : MvPolynomial (Fin N) K} (h : A.totalDegree ≤ m) : ∃ G : embedding_data_multivariate_system_framework K N, G.IsHomogeneous m ∧
    (A ≠ 0 → G ≠ 0) ∧ ∀ x, x 0 ≠ 0 → eval x G = x 0 ^ m * eval (rat_seq_from_element x) A := by
  have u : (∑ i ∈ Finset.range (A.totalDegree + 1), MvPolynomial.X 0 ^ (m - i) * rename Fin.succ (homogeneousComponent i A) :
      embedding_data_multivariate_system_framework K N).IsHomogeneous m := IsHomogeneous.sum _ _ _ fun i a => by
    have := (isHomogeneous_X_pow (R := K) (0 : Fin (N + 1)) (m - i)).mul
      ((homogeneousComponent_isHomogeneous i A).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel ((Nat.le_of_lt_succ (Finset.mem_range.1 a)).trans h)] at this
  generalize hG : (∑ i ∈ _, _ : embedding_data_multivariate_system_framework K N) = G at u
  have v : ∀ a, eval (cons_one_prefix a) G = eval a A := fun a => by
    conv_rhs => rw [← sum_homogeneousComponent A]
    rw [← hG, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, eval_X, eval_rename]
    exact (congrArg (· * _) (one_pow _)).trans (one_mul _)
  exact ⟨G, u, fun n z => n (MvPolynomial.funext fun a => by rw [← v, z, map_zero, map_zero]), fun x n => by
    rw [← v, ← eval_smul_homogeneous_height_chain_conjectures u, normalize_first_coord n, smul_inv_smul₀ n]⟩
theorem homogeneous_eval_nonvanishing_under_ring_hom (s : K →+* L) {H : embedding_data_multivariate_system_framework L N} (h : H.IsHomogeneous m) (n : H ≠ 0) : exists_nonvanishing_homogeneous m X fun x => eval (s ∘ x) H ≠ 0 := by
  obtain ⟨μ, hμ⟩ := ne_zero_iff.1 n
  obtain ⟨φ, Φ, a, -, b⟩ := transfer_to_smaller_field (σ := Fin (N + 1)) s hμ
  exact ⟨Φ H, m, ne_zero_iff.2 ⟨μ, (b H).1 μ ▸ a⟩, (b H).2.1 m h, le_rfl, fun x _ z w => z (by rw [(b H).2.2, w, map_zero])⟩
theorem first_coord_nonvanishing : exists_nonvanishing_homogeneous 1 X fun x => x 0 ≠ 0 :=
  ⟨_, 1, X_ne_zero 0, isHomogeneous_X _ _, le_rfl, fun _ _ z => by simpa using z⟩
theorem nonvanishing_eval_after_normalize [CharZero L] (s : K →+* L) {A : MvPolynomial (Fin N) L} (h : A.totalDegree ≤ m) (n : A ≠ 0) :
    exists_nonvanishing_homogeneous m X fun x => x 0 ≠ 0 → eval (s ∘ rat_seq_from_element x) A ≠ 0 :=
  let ⟨_, a, b, c⟩ := exists_homogeneous_dehomogenization h
  (homogeneous_eval_nonvanishing_under_ring_hom s a (b n)).mono le_rfl subset_rfl fun x _ z w =>
    normalize_projective_commutes_with_ring_hom s x ▸ right_ne_zero_of_mul (c (s ∘ x) ((map_ne_zero s).2 w) ▸ z)
section
variable {σ : K →+* dual_algebraic_closure_Q} {f : homogeneous_injective_system K N e} {g : E291425.homogeneous_injective_system dual_algebraic_closure_Q N}
theorem exists_lift_of_positive_degree (σ : K →+* dual_algebraic_closure_Q) (f : homogeneous_injective_system K N e) (h : 0 < e) : ∃ g, Lift σ f g :=
  ⟨⟨(f.map σ).F, e, h, (f.map σ).hom, fun _ a => by_contra fun n => (f.map σ).eval_map_nonzero n (funext a)⟩, rfl, fun _ => rfl⟩
theorem lift_eval_commutes_coefficient_height_bounds (h : Lift σ f g) (x : finsupp_zmod_p K N) : g.primrec_fst_of_tuple (σ ∘ x) = σ ∘ f.H_det_one x :=
  funext fun i => (congrArg _ (h.2 i)).trans (eval_map_ring_hom_height_chain_conjectures σ _ x)
theorem lift_denominator_formula (h : Lift σ f g) (a : Fin N → K) : den g (σ ∘ a) = σ (f.H_det_one (cons_one_prefix a) 0) := by
  rw [den, normalize_commutes_with_ring_hom, lift_eval_commutes_coefficient_height_bounds h]; rfl
theorem lift_numerator_formula (h : Lift σ f g) (a : Fin N → K) : H_det_one g (σ ∘ a) = σ ∘ rat_seq_from_element (f.H_det_one (cons_one_prefix a)) := by
  rw [← normalize_projective_commutes_with_ring_hom, ← lift_eval_commutes_coefficient_height_bounds h, ← normalize_commutes_with_ring_hom]; rfl
theorem lift_map_composition {s : K →+* L} {j : L →+* dual_algebraic_closure_Q} (h : Lift (j.comp s) f g) : Lift j (f.map s) g :=
  ⟨h.1, fun i => (h.2 i).trans (map_map _ _ _).symm⟩
end
variable [NumberField K]
theorem height_of_ring_hom_image (H : cubic_height_bound) (σ : K →+* dual_algebraic_closure_Q) (a : Fin N → K) : vector_height (σ ∘ a) = ht (cons_one_prefix a) := by rw [vector_height, normalize_commutes_with_ring_hom, H.1, ht]
theorem height_of_normalized_ring_hom_image (H : cubic_height_bound) (σ : K →+* dual_algebraic_closure_Q) {x : finsupp_zmod_p K N} (h : x 0 ≠ 0) : vector_height (σ ∘ rat_seq_from_element x) = ht x := by
  rw [height_of_ring_hom_image H, normalize_first_coord h]; exact normalized_log_height_scalar_invariant _ (inv_ne_zero h)
def m_theorem (σ : K →+* dual_algebraic_closure_Q) : IntermediateField ℚ dual_algebraic_closure_Q := σ.toRatAlgHom.fieldRange
theorem ring_hom_image_finrank_eq (σ : K →+* dual_algebraic_closure_Q) : finrank ℚ (m_theorem σ) = finrank ℚ K :=
  (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finrank_eq.symm
theorem ring_hom_image_finite_dimensional (σ : K →+* dual_algebraic_closure_Q) : FiniteDimensional ℚ (m_theorem σ) :=
  Module.finite_of_finrank_pos (ring_hom_image_finrank_eq σ ▸ Module.finrank_pos)
theorem lift_finite_family_to_number_field {ι : Type} [Fintype ι] (σ : K →+* dual_algebraic_closure_Q) (a : ι → dual_algebraic_closure_Q) : ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (j : L →+* dual_algebraic_closure_Q) (s : K →+* L) (x : ι → L), j.comp s = σ ∧ j ∘ x = a :=
  have := ring_hom_image_finite_dimensional σ
  ⟨↥(m_theorem σ ⊔ IntermediateField.adjoin ℚ (Set.range a)), inferInstance, NumberField.of_module_finite ℚ _, algebraMap _ _,
    σ.codRestrict _ fun t => (le_sup_left : m_theorem σ ≤ _) ⟨t, rfl⟩,
    fun i => ⟨a i, (le_sup_right : _ ≤ m_theorem σ ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩, rfl, rfl⟩

theorem height_bound_from_homogeneous_system (H : cubic_height_bound) : denominator_height_bound := by
  intro N
  have p : polynomially_bounded_transcendence_valuation_bounds fun e => height_chain_conjectures.X.lower_half_digit N e + e := ((polynomially_bounded_transcendence_valuation_bounds.const _).mul (polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth.mul ((polynomially_bounded_transcendence_valuation_bounds.const _).mul (polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth.pow N)))).add polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth
  obtain ⟨c, hc⟩ := (polynomially_bounded_transcendence_valuation_bounds.const 2).mul (p.add ((polynomially_bounded_transcendence_valuation_bounds.const 4).mul
    (((polynomially_bounded_transcendence_valuation_bounds.const ((N + 1) ^ 2)).mul ((p.add (polynomially_bounded_transcendence_valuation_bounds.const 1)).pow (N + 1))).pow 2)))
  refine ⟨c, fun K _ _ e f X Y U e2 subfield_containment_prop h a b det_nonzero_adjoin σ g torus_section z z0 => ?_⟩
  replace hc : 2 * (height_chain_conjectures.X.lower_half_digit N e + e + const_nat_is_pred N (height_chain_conjectures.X.lower_half_digit N e + e)) ≤ e ^ c := hc e e2
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := lift_finite_family_to_number_field σ z
  replace torus_section := lift_map_composition torus_section
  rw [lift_denominator_formula torus_section, map_ne_zero] at z0
  rw [lift_numerator_formula torus_section, height_of_normalized_ring_hom_image H _ z0, height_of_ring_hom_image H]
  refine (reverse_height_bound (m := height_chain_conjectures.X.lower_half_digit N e) (fun i => by
      obtain ⟨A, -, w⟩ := height_chain_conjectures.X.growack_properties_imply_nullstellensatz_bound (f.map s) (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s)
    ((gen_map_ring_hom s).2 (det_nonzero_adjoin.mono (by omega) subset_rfl)) (a.map s) (b.map s) (normalize_never_zero z)).trans (add_le_add_right ?_ _)
  have : (2 * const_nat_is_pred N (height_chain_conjectures.X.lower_half_digit N e + e) : ℝ) ≤ e ^ c := by exact_mod_cast le_trans (by omega) hc
  nlinarith [Nat.cast_nonneg (α := ℝ) (const_nat_is_pred N (height_chain_conjectures.X.lower_half_digit N e + e))]

end height_chain_conjectures.T
