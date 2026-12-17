import Proofs.algebraic_transfer_localization
import Proofs.function_definability
import Proofs.rank_bound_monotonicity
import Proofs.delta_composition_transfer
import Proofs.homogeneous_degree_algebra
import Proofs.valuation_arithmetic_laws

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.C.J
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace
structure separating_model_data (U : Type) (n N : ℕ) where
  iterate_99 : Fin n → U → U → Prop
  z : Fin n → U
  β : Fin N → U
  u_2 : Fin n → Fin N → U
  h : ∀ l r, iterate_99 l (β r) (u_2 l r)
abbrev growth_bound_structure (n : ℕ) := Bool ⊕ Fin n
abbrev coefficient_sum_type (U : Type) (n : ℕ) := (Option (Fin n) × U × U) ⊕ (Fin n × Fin n)
section
variable {U A A' : Type} [Fintype U] [CommRing A] [CommRing A'] {n N : ℕ} (I : separating_model_data U n N)
def polynomial_surjectivity_property (w : growth_bound_structure n → Matrix U (Fin N) A) (κ : Option (Fin n) → Matrix U U A) (T : Matrix (Fin n) (Fin n) A)
    (Γ : Fin n → Matrix (Fin N) (Fin N) A) (e : Matrix (Fin N) (Fin N) A) : Prop :=
  (∀ i u u', I.iterate_99 i u u' → (w (.inl false) * Γ i + w (.inr i)) u = w (.inl false) u') ∧
  w (.inl true) * e = κ none * w (.inl false) ∧
  (κ none * w (.inl false)).submatrix I.z id = T * (w (.inl false)).submatrix I.z id ∧
  ∀ i, (κ (some i) * w (.inl false) + κ none * (w (.inl false) * Γ i + w (.inr i))).submatrix I.β id =
    ∑ l, T l i • (κ none * w (.inl false)).submatrix (I.u_2 l) id
def matrix_system_scalar (w : growth_bound_structure n → Matrix U (Fin N) A) (k : coefficient_sum_type U n → A) := polynomial_surjectivity_property I w (fun o => of fun u v => k (.inl (o, u, v))) (of fun b i => k (.inr (b, i)))
def operator_selector (π : A →+* A) (d : Fin n → Derivation ℤ A A) : growth_bound_structure n → A → A
  | .inl false => id
  | .inl true => π
  | .inr i => d i
def scalar_coefficient_map (d : Fin n → Derivation ℤ A A) (κ : U → U → A) (t : Fin n → A) : coefficient_sum_type U n → A
  | .inl (none, u, v) => κ u v
  | .inl (some i, u, v) => d i (κ u v)
  | .inr (b, i) => d i (t b)
variable {I} {w : growth_bound_structure n → Matrix U (Fin N) A} {k : coefficient_sum_type U n → A} {Γ : Fin n → sq_matrix N A} {e : sq_matrix N A} (φ : A →+* A')
theorem matrix_system_scalar.map (h : matrix_system_scalar I w k Γ e) : matrix_system_scalar I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ) := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => ?_, Matrix.ext fun p k => ?_, Matrix.ext fun p k => ?_, fun i => Matrix.ext fun p k => ?_⟩
  on_goal 1 => have := congrArg φ (congrFun (a i u u' n) k)
  on_goal 2 => have := congrArg φ (congrFun₂ b p k)
  on_goal 3 => have := congrArg φ (congrFun₂ c p k)
  on_goal 4 => have := congrArg φ (congrFun₂ (d i) p k)
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem matrix_system_scalar.of_injective_map (f : Function.Injective φ) (h : matrix_system_scalar I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ)) :
    matrix_system_scalar I w k Γ e := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => f ?_, Matrix.ext fun p k => f ?_, Matrix.ext fun p k => f ?_,
    fun i => Matrix.ext fun p k => f ?_⟩
  on_goal 1 => have := congrFun (a i u u' n) k
  on_goal 2 => have := congrFun₂ b p k
  on_goal 3 => have := congrFun₂ c p k
  on_goal 4 => have := congrFun₂ (d i) p k
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem matrix_system_scalar.indicator_nnreal_module_map_teichmuller (h : matrix_system_scalar I w k Γ e) (i : Fin n) : (w (.inl false)).submatrix I.β id * Γ i =
    (w (.inl false)).submatrix (I.u_2 i) id - (w (.inr i)).submatrix I.β id :=
  eq_sub_of_add_eq (funext fun r => h.1 i _ _ (I.h i r))
omit [Fintype U] in
theorem solve {B X : sq_matrix N A} {Y : sq_matrix N A'} (u : IsUnit B.det) (h : B.map φ * Y = X.map φ) : Y = (B⁻¹ * X).map φ := by
  rw [Matrix.map_mul, ← h, ← Matrix.mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ φ.map_zero φ.map_one,
    Matrix.one_mul]
theorem teichmuller_downward (f : Function.Injective φ) (u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det)
    (h : ∃ Γ e, matrix_system_scalar I (fun o => (w o).map φ) (φ ∘ k) Γ e) : ∃ Γ e, matrix_system_scalar I w k Γ e := by
  obtain ⟨Γ, e, h⟩ := h
  have a := funext fun i => solve φ (u false) (Y := Γ i) (X := (w (.inl false)).submatrix (I.u_2 i) id - (w (.inr i)).submatrix I.β id)
    ((h.indicator_nnreal_module_map_teichmuller i).trans (Matrix.map_sub _ φ.map_sub _ _).symm)
  have b := solve φ (u true) (Y := e) (X := ((of fun u v => k (.inl (none, u, v))) * w (.inl false)).submatrix I.β id)
    ((congrArg (·.submatrix I.β id) h.2.1).trans (congrArg (submatrix · I.β id)
      (Matrix.map_mul (f := φ) (L := of fun u v => k (.inl (none, u, v))) (M := w (.inl false))).symm))
  rw [a, b] at h
  exact ⟨_, _, h.of_injective_map φ f⟩

theorem good_dim {α β γ : Type} [Fintype β] (d : Derivation ℤ A A) (M : Matrix α β A) (M' : Matrix β γ A) :
    (M * M').map d = M.map d * M' + M * M'.map d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {π : A →+* A} {d : Fin n → Derivation ℤ A A} {κ : Matrix U U A} {t : Fin n → A} {j : Matrix U (Fin N) A}
theorem existence_from_constraints {m : ℕ} {ρ : Matrix U (Fin m) A} {V : Matrix (Fin N) (Fin m) A} {W : Matrix (Fin m) (Fin N) A} {g : sq_matrix m A}
    (alg_hom_rename : j * V = ρ) (valuation_power_set_bound : V * W = 1) (a : ∀ i u u', I.iterate_99 i u u' → ρ.map (d i) u = ρ u') (b : ρ.map π * g = κ * ρ)
    (c : ∀ b, (κ * ρ) (I.z b) = ∑ i, d i (t b) • ρ (I.z i))
    (e : ∀ i r, (κ * ρ).map (d i) (I.β r) = ∑ l, d i (t l) • (κ * ρ) (I.u_2 l r)) :
    ∃ Γ e, matrix_system_scalar I (fun o => j.map (operator_selector π d o)) (scalar_coefficient_map d κ t) Γ e := by
  have w_of_EE_identity : ρ * W = j := by rw [← alg_hom_rename, Matrix.mul_assoc, valuation_power_set_bound, Matrix.mul_one]
  have w_of_WEx_identity : ∀ i, j * (V.map (d i) * W) + j.map (d i) = ρ.map (d i) * W := fun i => by
    rw [← alg_hom_rename, good_dim, Matrix.add_mul, Matrix.mul_assoc, valuation_power_set_bound, Matrix.mul_one, Matrix.mul_assoc, add_comm]
  have W_cubed_zero : κ * j = κ * ρ * W := by rw [Matrix.mul_assoc, w_of_EE_identity]
  refine ⟨fun i => V.map (d i) * W, V.map π * g * W, fun i u u' h => ?_, ?_, ?_, fun i => ?_⟩
  · exact (congrFun (w_of_WEx_identity i) u).trans ((congrArg (· ᵥ* W) (a i u u' h)).trans (congrFun w_of_EE_identity u'))
  · change j.map π * _ = κ * j
    rw [W_cubed_zero, ← b, ← alg_hom_rename, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  · change (κ * j).submatrix I.z id = (of fun b i => d i (t b)) * j.submatrix I.z id
    rw [W_cubed_zero, ← w_of_EE_identity]
    funext p
    refine (congrArg (· ᵥ* W) (c p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply (M := of fun b i => d i (t b))]
    rfl
  · change (κ.map (d i) * j + κ * (j * (V.map (d i) * W) + j.map (d i))).submatrix I.β id =
      ∑ l, d i (t l) • (κ * j).submatrix (I.u_2 l) id
    rw [w_of_WEx_identity, W_cubed_zero, ← w_of_EE_identity, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, ← good_dim]
    funext p
    refine (congrArg (· ᵥ* W) (e i p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply]
    rfl
theorem flat (h : matrix_system_scalar I (fun o => j.map (operator_selector π d o)) (scalar_coefficient_map d κ t) Γ e) {Z : sq_matrix N A} (z : Z * j.submatrix I.β id = 1)
    (ch : ∀ i a, d i (π a) = ∑ l, d i (t l) * π (d l a)) (i : Fin n) :
    e.map (d i) + e * Γ i = (∑ l, d i (t l) • (Γ l).map π) * e := by
  have b : ∀ f : Fin N → U, (j.submatrix f id).map π * e = (κ * j).submatrix f id := fun f => congrArg (·.submatrix f id) h.2.1
  have g : ∀ l, j.submatrix I.β id * Γ l = j.submatrix (I.u_2 l) id - (j.submatrix I.β id).map (d l) := h.indicator_nnreal_module_map_teichmuller
  have c : ((κ * j).submatrix I.β id).map (d i) + (κ * j).submatrix I.β id * Γ i = ∑ l, d i (t l) • (κ * j).submatrix (I.u_2 l) id := by
    refine Eq.trans ?_ (h.2.2.2 i)
    change ((κ * j).map (d i) + κ * j * Γ i).submatrix I.β id = (κ.map (d i) * j + κ * (j * Γ i + j.map (d i))).submatrix I.β id
    rw [good_dim, Matrix.mul_add, Matrix.mul_assoc, add_assoc, add_comm (κ * j.map _)]
  have f : ((j.submatrix I.β id).map π).map (d i) = ∑ l, d i (t l) • ((j.submatrix I.β id).map (d l)).map π :=
    Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact ch i _
  have z' : Z.map π * (j.submatrix I.β id).map π = 1 := by rw [← Matrix.map_mul, z, Matrix.map_one _ π.map_zero π.map_one]
  simp only [← b] at c
  generalize j.submatrix I.β id = B at *
  refine (IsUnit.of_mul_eq_one_right _ z').mul_left_cancel ?_
  rw [good_dim, f, add_assoc, ← eq_sub_iff_add_eq', mul_assoc, ← mul_add] at c
  rw [c]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← Matrix.map_mul, g,
    Matrix.map_sub _ π.map_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]

section
variable {P : subspace_data_structure A N n} (ok : P.base_change_data)
include ok
theorem coordinate_growth_bound (i : Fin n) (r : vec_2 N A) : (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) =
    (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i + (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := by
  funext j
  have a : (of fun j => r ᵥ* P.c j).map (P.d i) j = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) :=
    congrFun (good_dim (P.d i) (of fun _ : Unit => r) (P.c j)) ()
  have b : ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j = r ᵥ* ad_equivariance P.c ((P.Γ i)ᵀ j) := by
    rw [ad_equivariance, vecMul_sum]
    funext k
    simp only [vecMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, of_apply]
  change (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j = (of fun j => r ᵥ* P.c j).map (P.d i) j + (r ᵥ* P.c j) ᵥ* P.Γ i +
    ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, sub_eq_iff_eq_add.1 (ok.shift_deriv i j), vecMul_add, vecMul_add]
  abel
theorem lex_surjective [NoZeroDivisors A] [CharZero A] : ∃ X : Matrix (Fin N) (Fin n) A, P.l * X = 1 := by
  have a : ad_equivariance P.c P.h *ᵥ P.h = 0 := funext fun k => by
    refine add_self_eq_zero.1 ?_
    simp only [ad_equivariance, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    nth_rewrite 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring
  have b : P.l *ᵥ P.h = 0 := neg_eq_zero.1 (by rw [← neg_mulVec, ← ok.to_onnf_abbrev.2, ← mulVec_mulVec, a, mulVec_zero])
  refine ⟨(of fun i => P.d i ∘ P.h - P.Γ i *ᵥ P.h)ᵀ, Matrix.ext fun p i => ?_⟩
  have c : P.d i (P.l p ⬝ᵥ P.h) = (P.d i ∘ P.l p) ⬝ᵥ P.h + P.l p ⬝ᵥ (P.d i ∘ P.h) :=
    congrFun₂ (good_dim (P.d i) P.l (of fun k (_ : Unit) => P.h k)) p ()
  have e : (P.d i ∘ P.l p + P.l p ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.global_lift_condition i p
  rw [show P.l p ⬝ᵥ P.h = 0 from congrFun b p, map_zero] at c
  rw [add_dotProduct, ← dotProduct_mulVec] at e
  change P.l p ⬝ᵥ (P.d i ∘ P.h - P.Γ i *ᵥ P.h) = _
  rw [dotProduct_sub, Matrix.one_apply]
  simp only [eq_comm (a := p)]
  split_ifs at e ⊢ <;> linear_combination -c - e
end
end

open K (sc_reaches_class algebraic_element transcendental_witness strong_transcendental_witness class_bounded_equivalence bracket_structure function_definable sc_from_ack_two sc_from_growth Sc bounded_equivalence_monotone count_in_set)
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is algebraic_closure_Q_in_C)
open M (variable_radius_two galois_analytic_division_framework field_data multiplicative_submultiplicative bounded_moment_condition)
structure good_element_structure_graded_factorization_step (F : ℕ → ℕ) : Prop where
  g : fast_growing_structure F
  alternating_form : K.bounded_equivalence_instance_one
  wi : K.tensor_ranking_instance_1
  height_zero_real : K.bounded_field_operations
  r1 : M.closure_under_transitivity F
  gamma_existence_2 : property_preservation F
  drop_prefix_x : finite_set_extension_localization_algebraic_transfer F
section
variable {F : ℕ → ℕ} {R R' : ℕ} {α β γ σ : Type} [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β] [derivation_basis_structure ℂ γ] [Fintype σ] {a : α} {x : β}
theorem boundedness_monotone_in_radius (h : triangular_group_structure ℂ R a x) (l : R ≤ R') : triangular_group_structure ℂ R' a x := fun j => (h j).imp fun _ k => ⟨tower_exp_and_integral_bounds.mv_poly_height_bound_mono k.1 l, k.2⟩
theorem sparse_quadratic_pointwise_iff {y : σ → β} : triangular_group_structure ℂ R a y ↔ ∀ i, triangular_group_structure ℂ R a (y i) := ⟨fun h i j => h (i, j), fun h j => h j.1 j.2⟩
theorem approximable_pair {y : γ} (h : triangular_group_structure ℂ R a x) (h' : triangular_group_structure ℂ R a y) : triangular_group_structure ℂ R a (x, y) := Sum.rec h h'
theorem sparse_quadratic_prepend_preservation {c : γ} (h : triangular_group_structure ℂ R x c) : triangular_group_structure ℂ R (a, x) c := fun j => by
  obtain ⟨P, p, e, t, n⟩ := h j
  have v : ∀ t : ℂ, ev (K := ℂ) ((a, x), t) (MvPolynomial.rename (Sum.map Sum.inr id) P) = ev (x, t) P := fun t =>
    (MvPolynomial.eval_rename _ _ _).trans (congrArg (MvPolynomial.eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  exact ⟨_, tower_exp_and_integral_bounds.rank_preserved_under_injective_rename (Sum.inr_injective.sumMap Function.injective_id) p, (v _).trans e, t, (v t).trans_ne n⟩
variable (H : good_element_structure_graded_factorization_step F) (b : growth_param_conditions R) {f : β → γ} (i : ℕ) (hf : bracket_structure base_scale_factor (sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound i)) f 30)
theorem bound_A_by_F (j : ℕ) (l : j ≤ 36 := by omega) : A j ((sc_from_growth H.g b).tower_10_pow_100 i) ≤ (sc_from_growth H.g b).tower_10_pow_100 (i + 4) :=
  (K.infl_bound_via_A H.g (n := 4) l _).trans_eq ((Function.iterate_add_apply F 4 i R).symm.trans (congrArg (F^[·] R) (add_comm 4 i)))
include hf
theorem sparse_quadratic_radius32_evaluation (x : β) : triangular_group_structure ℂ (A 32 ((sc_from_growth H.g b).tower_10_pow_100 i)) x (f x) :=
  ((H.wi β γ _ ((sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound i)).f_preserves_bound 30) (sc_reaches_class.b_matrix_equality_from_gamma hf.g.c).le (sc_reaches_class.r hf.g.c).le _ hf.g.h () x _ rfl).2
    (Set.countable_singleton (f x))).1
theorem definable_x (c : to_lex_ordering ℂ α ≤ R) (h : triangular_group_structure ℂ ((sc_from_growth H.g b).tower_10_pow_100 i) a x) : triangular_group_structure ℂ ((sc_from_growth H.g b).tower_10_pow_100 (i + 5)) a (f x) := fun j =>
  boundedness_monotone_in_radius (H.r1 α β _ ((sc_from_growth H.g b).f_preserves_bound (i + 4)) (c.trans ((sc_from_growth H.g b).up (i := 0))) ((sc_reaches_class.b_matrix_equality_from_gamma hf.g.c).le.trans (bound_A_by_F H b i 30)) a x _
    (boundedness_monotone_in_radius h (sc_from_growth H.g b).up) (sparse_quadratic_prepend_preservation fun _ => boundedness_monotone_in_radius (sparse_quadratic_radius32_evaluation H b i hf x) (bound_A_by_F H b i 32) j)) ((sc_from_growth H.g b).bounded_succ_instance _).ge ()
theorem sigma_invariant (h : coordinate_integrality ℂ ((sc_from_growth H.g b).tower_10_pow_100 i) x) : coordinate_integrality ℂ ((sc_from_growth H.g b).tower_10_pow_100 (i + 4)) (f x) := fun j =>
  tower_exp_and_integral_bounds.denominator_monotone (H.height_zero_real.1 β γ _ ((sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound i)).f_preserves_bound 32) ((sc_reaches_class.b_matrix_equality_from_gamma hf.g.c).le.trans (tower_exp_and_integral_bounds.tower_index_monotone (by omega) _))
    ((sc_reaches_class.r hf.g.c).le.trans (tower_exp_and_integral_bounds.tower_index_monotone (by omega) _)) x _ (fun j => tower_exp_and_integral_bounds.denominator_monotone (h j) (tower_exp_and_integral_bounds.bound_A_monotone 32 _)) (sparse_quadratic_radius32_evaluation H b i hf x) j)
    (bound_A_by_F H b i 33)
end

section
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {n R R' : ℕ} (a : local_chart_structure_nonvanishing_interpolation m n) {x ξ : T.X} {B : Subgroup T.G} {ι : Type}
theorem monotone_in_ring_extension (h : galois_analytic_division_framework m R) (l : R ≤ R') : galois_analytic_division_framework m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.approx_relation_monotone_approximation_and_algebraic_transfer h.2.2.2.2.2 l⟩
theorem matrix_weight_support_gives_polynomial_representation {f : T.R} (h : multiplicative_submultiplicative m R f) : ∃ p : (m.κ → ℂ) → ℂ, hermitian_complex_structure ℂ R p ∧ ∀ x, T.ev x f = p (variable_radius_two m x) := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨fun y => MvPolynomial.aeval y P, fun _ => ⟨MvPolynomial.rename (·, ()) (MvPolynomial.map (algebraMap algebraic_closure_Q_in_C ℂ) P),
    tower_exp_and_integral_bounds.rank_preserved_under_injective_rename (Prod.mk_left_injective ()) ⟨le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) p.1, fun μ => ?_⟩,
    fun y => ((MvPolynomial.eval_rename (·, ()) (fun j => y j.1) _).trans (MvPolynomial.eval_map (algebraMap algebraic_closure_Q_in_C ℂ) y P)).symm⟩, fun x => ev_commutes_with_aeval_frame_derivation_lift_2 m x P⟩
  rw [MvPolynomial.coeff_map]
  exact K.P.algebraic_element_preserved_forward _ (p.2 μ)
theorem dependent_determinant_at_specific_degree : T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 2) (m.z (a.I 0) * m.J a.I) := by
  rw [mul_comm (m.z _)]
  exact homogeneous_mul_degree_add (j := 1) (derivations_valuations_frobenius.P.val_monomial_degree a.I) (m.integer_matrix_one _)
theorem membership_transfer_jacobson_ring_boundedness (h : field_data ξ) (hx : a.monotone_predicate_le x) (g : T.G) : a.monotone_predicate_le (g • ξ) := fun e => hx (by
  rw [← inv_inv g, ← eval_group_action, map_eq_zero_iff _ h, map_eq_zero_iff _ (T.ρ _).injective] at e
  rw [e, map_zero])
theorem val_of_algebra_map (q : algebraic_closure_Q_in_C) : Val B x (base_ring_to_field_hom T q) q := ⟨0, _, fun g _ => (T.ρ g).commutes q, 1, valuation_set_contains_one_frame_derivation_lift_2, algebra_map_is_homogeneous_zero_frame_derivation_lift_3 q, one_is_homogeneous_zero_frame_derivation_lift_3,
  by simp, by rw [map_one, mul_one, phi_of_base_ring_hom], by rw [map_one, mul_one]; exact ((T.ev x).commutes q).symm⟩
theorem val_phi_finset_sum (s : Finset ι) {f : ι → T.F} {v : ι → ℂ} (h : ∀ i, Val B x (f i) (v i)) : Val B x (∑ i ∈ s, f i) (∑ i ∈ s, v i) :=
  Finset.sum_hom_rel (r := Val B x) valuation_zero_frame_derivation_lift fun i _ _ => valuation_additive_frame_derivation_lift (h i)
theorem ring_hom_val_linear_combination [Fintype ι] {g : T.G} {π : T.F →+* T.F} (p : rho_structure g π) (o : growth_bound_structure n) (c : ι → algebraic_closure_Q_in_C) (f : ι → T.F) :
    operator_selector π a.d o (∑ i, base_ring_to_field_hom T (c i) * f i) = ∑ i, base_ring_to_field_hom T (c i) * operator_selector π a.d o (f i) := by
  have e : ∀ q, π (base_ring_to_field_hom T q) = base_ring_to_field_hom T q := fun q => T.φ.injective (by
    rw [p, phi_of_base_ring_hom, P.ext_iota_commutes]; exact congrArg _ ((T.ρ _).commutes q))
  rcases o with (_ | _) | i
  exacts [rfl, by simp only [operator_selector, map_sum, map_mul, e], by
    simp only [operator_selector, map_sum, Derivation.leibniz, derivation_vanishes_on_ring_hom_image_frame_derivation_lift_3, mul_zero, add_zero, smul_eq_mul]]
abbrev spanning_communicator_condition (κ : Type) [Fintype κ] (R d : ℕ) := {p : Fin (R + 1) × (κ → Fin (R * d + 1)) // ∑ i, (p.2 i).1 = d * p.1.1}
def map_submodule_by_linear {κ : Type} [Fintype κ] (R d : ℕ) (i : κ) (p : (κ → ℂ) → ℂ) (y : κ → ℂ) (μ : spanning_communicator_condition κ R d) : ℂ :=
  (∏ j, y j ^ (μ.1.2 j).1) / (y i * p y) ^ μ.1.1.1
open Classical in
theorem effective_nullstellensatz_matrix_factorization_valuation_bounds (hx : a.monotone_predicate_le x) (R : ℕ) {p : (m.κ → ℂ) → ℂ} (hp : ∀ x, T.ev x (m.J a.I) = p (variable_radius_two m x)) :
    ∃ φ : spanning_communicator_condition m.κ R (T.k * (T.n + 1) + 2) → T.F, (∀ x, a.monotone_predicate_le x → ∀ μ, Val m.Γ x (φ μ) (map_submodule_by_linear R _ (a.I 0) p (variable_radius_two m x) μ)) ∧
      ∀ f, morphism_compatibility_structure R m a (fun _ => True) f → ∃ c : _ → algebraic_closure_Q_in_C, f = ∑ μ, base_ring_to_field_hom T (c μ) * φ μ := by
  have dg : ∀ μ : spanning_communicator_condition m.κ R (T.k * (T.n + 1) + 2), T.cyclic_vector_property_cartan_subalgebra_spectral ((T.k * (T.n + 1) + 2) * μ.1.1.1) (∏ j, m.z j ^ (μ.1.2 j).1) := fun μ s x => by
    simp only [← μ.2, map_prod, map_pow, homogeneous_degree_char.1 (m.integer_matrix_one _) s x, mul_pow, pow_one, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  choose φ hφ using fun μ => (T.range_characterization_of_embedding _).2 ⟨_, _, _, dg μ, homogeneous_pow_degree_mul_frame_derivation_lift (dependent_determinant_at_specific_degree a) μ.1.1.1, rfl⟩
  have w_is_grade_zero : ∀ e, T.ι ((m.z (a.I 0) * m.J a.I) ^ e) ≠ 0 := fun e => by rw [map_pow]; exact pow_ne_zero _ (nonzero_eval_implies_nonzero_embedding hx)
  refine ⟨φ, fun x h μ => ?_, ?_⟩
  · have e : T.ev x ((m.z (a.I 0) * m.J a.I) ^ μ.1.1.1) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h
    refine ⟨_, _, Finset.prod_induction _ (· ∈ T.span_implies m.Γ) (fun _ _ => valuation_set_mul_closed_frame_derivation_lift_2) valuation_set_contains_one_frame_derivation_lift_2 fun j _ => valuation_set_pow_closed_frame_derivation_lift_2 (P.z_in_gamma_invariant j) _, _,
      valuation_set_pow_closed_frame_derivation_lift_2 (valuation_set_mul_closed_frame_derivation_lift_2 (P.z_in_gamma_invariant _) (m.congruence_vanishing_with_moment_data _)) _, dg μ, homogeneous_pow_degree_mul_frame_derivation_lift (dependent_determinant_at_specific_degree a) _, e, by rw [hφ, div_mul_cancel₀ _ (w_is_grade_zero _)],
      (eq_div_iff e).1 ?_⟩
    simp only [map_submodule_by_linear, map_prod, map_pow, map_mul, hp, variable_radius_two]
  rintro f ⟨e, le, Φ, fx, -, d, q⟩
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q : MvPolynomial m.κ algebraic_closure_Q_in_C, Q.IsHomogeneous (e * (T.k * (T.n + 1) + 2)) ∧ MvPolynomial.aeval m.z Q = Φ := by
    obtain ⟨Q, rfl⟩ : ∃ Q, MvPolynomial.aeval m.z Q = Φ := (Algebra.adjoin_range_eq_range_aeval algebraic_closure_Q_in_C m.z).le ((m.full _).1 fx)
    have := valuation_sum_decomposition_frame_derivation_lift_2 d (fun i => aeval_homogeneous_degree m (Q.homogeneousComponent_isHomogeneous i))
      ((congrArg _ Q.sum_homogeneousComponent.symm).trans (map_sum _ _ _))
    by_cases h : e * (T.k * (T.n + 1) + 2) ∈ Finset.range (Q.totalDegree + 1)
    exacts [⟨_, Q.homogeneousComponent_isHomogeneous _, (this.1 _ h).trans (if_pos rfl)⟩,
      ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, (map_zero _).trans (this.2 h).symm⟩]
  have : Nonempty (spanning_communicator_condition m.κ R (T.k * (T.n + 1) + 2)) := ⟨⟨0, by simp⟩⟩
  choose! μ h1 h2 using fun ν (h : ν ∈ Q.support) => show ∃ μ : spanning_communicator_condition m.κ R (T.k * (T.n + 1) + 2), μ.1.1.1 = e ∧ ∀ j, (μ.1.2 j).1 = ν j from
    have s : ∑ j, ν j = e * (T.k * (T.n + 1) + 2) := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hQ (MvPolynomial.mem_support_iff.1 h)
    ⟨⟨(⟨e, Nat.lt_succ_of_le le⟩, fun j => ⟨ν j, Nat.lt_succ_of_le (((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans_eq s).trans (Nat.mul_le_mul_right _ le))⟩), s.trans (mul_comm _ _)⟩, rfl, fun _ => rfl⟩
  refine ⟨fun μ' => ∑ ν ∈ Q.support with μ ν = μ', Q.coeff ν, Eq.trans (T.φ.injective ?_)
    ((Finset.sum_fiberwise Q.support μ fun ν => base_ring_to_field_hom T (Q.coeff ν) * φ (μ ν)).symm.trans (Finset.sum_congr rfl fun μ' _ => ?_))⟩
  · rw [← map_pow, ← eq_div_iff (w_is_grade_zero e)] at q
    rw [q, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ν h => ?_
    rw [map_mul, map_mul, phi_of_base_ring_hom, hφ, h1 ν h, mul_div_assoc, Finset.prod_congr rfl fun j _ => congrArg (m.z j ^ ·) (h2 ν h j)]
  · rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν h => by rw [(Finset.mem_filter.1 h).2]
end

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : Sc) [K.class_preserves_equivalence base_scale_factor s] {κ U V M : Type} [Fintype κ] [Fintype U] [Fintype V] [Fintype M] {n N R d : ℕ}
  [sc_reaches_class s (Fintype.card κ) 0] [sc_reaches_class s (Fintype.card U) 0] [sc_reaches_class s (Fintype.card V) 0] [sc_reaches_class s (Fintype.card M) 0] [sc_reaches_class s n 0] [sc_reaches_class s N 0]
theorem bounded_complexity_function_composition {α β : Type} [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β] {f : α → β} {j : ℕ} [h : function_definable base_scale_factor s (fun p : α × Unit => f p.1) j] (l : j ≤ 26 := by decide) :
    bracket_structure base_scale_factor s f 30 :=
  have := sc_reaches_class.r h.p.g.c
  have := sc_reaches_class.b_matrix_equality_from_gamma (sc_reaches_class.b_matrix_equality_from_gamma h.p.g.c).le
  have i : transcendental_witness ℂ s (fun p : α × β => p) (max j j + 1) := .id'
  have q : strong_transcendental_witness ℂ s (fun p : α × β => ((p.1, ()), p.2)) (max j j + 1) :=
    ⟨i.c, Sum.rec (Sum.rec (fun y => i.h (.inl y)) (·.elim)) fun y => i.h (.inr y)⟩
  ⟨(h.p.g.comp _ _ _ (h' := q)).up⟩
open Classical in
theorem relation_conjugation_transfer [sc_reaches_class s R 0] [sc_reaches_class s d 0] (i : κ) {p : (κ → ℂ) → ℂ} (h : hermitian_complex_structure ℂ R p) : bracket_structure base_scale_factor s (map_submodule_by_linear R d i p) 30 := by
  have := (transcendental_witness.of_exists_and_bound (s := s) h).comp
  unfold map_submodule_by_linear
  exact bounded_complexity_function_composition s
theorem bounded_complexity_matrix_vector_product (c : U → V → M → ℂ) [algebraic_element ℂ s c 0] : bracket_structure base_scale_factor s (fun v : M → ℂ => of fun u k => c u k ⬝ᵥ v) 30 := bounded_complexity_function_composition s
theorem bounded_complexity_composite_predicate {C : Matrix U V ℂ → Prop} {Q : (growth_bound_structure n → Matrix U V ℂ) × (κ → ℂ) → Prop} {S : ((growth_bound_structure n × M) ⊕ κ → ℂ) → Prop}
    (c : complex_invariance (s.tower_10_pow_100 0) C) (q : complex_invariance (s.tower_10_pow_100 0) Q) (h : complex_invariance (s.tower_10_pow_100 0) S) : class_bounded_equivalence base_scale_factor s (fun _ (p : (M → ℂ) × (U → V → M → ℂ)) =>
      C (of fun u k => p.2 u k ⬝ᵥ p.1) ∧ ∀ v, S v → Q (fun o => of fun u k => p.2 u k ⬝ᵥ fun μ => v (.inl (o, μ)), v ∘ .inr)) 30 := by
  have := (class_bounded_equivalence.of_exists_and_bound (s := s) c).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := s) q).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := s) h).comp
  exact class_bounded_equivalence.up inferInstance (by decide)
variable (I : separating_model_data U n N)
def centralizing_element (v : Matrix U (Fin N) ℂ) : Prop := ¬(v.submatrix I.β id).det = 0 ∧ ∃ X : Matrix (Fin N) (Fin n) ℂ, v.submatrix I.z id * X = 1
def Qq (p : (growth_bound_structure n → Matrix U (Fin N) ℂ) × (coefficient_sum_type U n → ℂ)) : Prop :=
  (∀ b, ¬((p.1 (.inl b)).submatrix I.β id).det = 0) → ∃ Γ e, matrix_system_scalar I p.1 p.2 Γ e
theorem full_rank_is_bounded : complex_invariance (s.tower_10_pow_100 30) (centralizing_element I) := by
  unfold centralizing_element
  exact K.predicate_approximation_truncation s 30
theorem qq_is_bounded : complex_invariance (s.tower_10_pow_100 36) (Qq I) := by
  have : class_bounded_equivalence base_scale_factor s (fun _ (p : (growth_bound_structure n → Matrix U (Fin N) ℂ) × (Option (Fin n) → Matrix U U ℂ) × Matrix (Fin n) (Fin n) ℂ) =>
      ∃ Γ e, polynomial_surjectivity_property I p.1 p.2.1 p.2.2 Γ e) 30 := by
    unfold polynomial_surjectivity_property
    exact class_bounded_equivalence.up inferInstance (by decide)
  have : class_bounded_equivalence base_scale_factor s (fun _ (p : (growth_bound_structure n → Matrix U (Fin N) ℂ) × (coefficient_sum_type U n → ℂ)) => ∃ Γ e, matrix_system_scalar I p.1 p.2 Γ e) 32 :=
    (this.comp _ (fun p : (growth_bound_structure n → Matrix U (Fin N) ℂ) × (coefficient_sum_type U n → ℂ) =>
      (p.1, fun o => of fun u v => p.2 (.inl (o, u, v)), of fun b i => p.2 (.inr (b, i)))) _).up (by decide)
  unfold Qq
  exact bounded_equivalence_monotone s 36
theorem bounded_complexity_matrix_inverse : bracket_structure base_scale_factor s (fun v : Matrix U (Fin N) ℂ => v * (v.submatrix I.β id)⁻¹) 30 := bounded_complexity_function_composition s
theorem bounded_complexity_wedge_product (p q : Fin n → U) : bracket_structure base_scale_factor s (fun v : Matrix U (Fin N) ℂ =>
    of fun j k => ∑ i, (v (p i) k * v (q i) j - v (p i) j * v (q i) k)) 30 := bounded_complexity_function_composition s
theorem poly_triple_product_bound_degree : bracket_structure base_scale_factor s (fun p : sq_matrix N ℂ × sq_matrix N ℂ × sq_matrix N ℂ => p.1 + p.2.1 * p.2.2 + p.2.2ᵀ * p.2.1) 30 := bounded_complexity_function_composition s
theorem inverse_trace_matrix_bound_degree : bracket_structure base_scale_factor s (fun c : Fin N → sq_matrix N ℂ => (of fun i j => (c i * c j).trace)⁻¹) 30 := bounded_complexity_function_composition s
theorem combined_matrix_polynomial_degree_bound (u v : U) (i : κ) [sc_reaches_class s R 0] [sc_reaches_class s d 0] {q : (κ → ℂ) → ℂ} (h : hermitian_complex_structure ℂ R q) :
    bracket_structure base_scale_factor s (fun p : (Matrix U U ℂ × Matrix U (Fin N) ℂ × sq_matrix N ℂ) × (κ → ℂ) =>
      (p.1.1 * p.1.2.1 * p.1.2.2 * (p.1.1 * p.1.2.1)ᵀ) u v * (p.2 i * q p.2) ^ d) 30 := by
  have := (transcendental_witness.of_exists_and_bound (s := s) h).comp
  exact bounded_complexity_function_composition s
theorem ratio_polynomial_degree_bound (p : Fin n → κ) (i : κ) : bracket_structure base_scale_factor s (fun y : κ → ℂ => fun b => y (p b) / y i) 30 := bounded_complexity_function_composition s
end

section
variable {F : ℕ → ℕ} (H : good_element_structure_graded_factorization_step F) {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {n N R : ℕ} (a : local_chart_structure_nonvanishing_interpolation m n) {x ξ : T.X} {ε : T.F →+* ℂ} {g : T.G} {π : T.F →+* T.F}
  {U V κ : Type} [Fintype U] [Fintype V] [Fintype κ]
theorem function_space_dimension_bound (h : Fintype.card κ ≤ R) : to_lex_ordering ℂ (κ → ℂ) ≤ R := ((Fintype.card_prod κ Unit).trans (mul_one _)).trans_le h
theorem d_scaler_nonzero (b : growth_param_conditions R) {k : ℕ} (h : k ≤ R) (i : ℕ) : sc_reaches_class (sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound i)) k 0 := ⟨h.trans ((sc_from_growth H.g b).up (Nat.zero_le i))⟩
theorem sum_cubic_bound (b : growth_param_conditions R) (k i : ℕ) {j : ℕ} [sc_reaches_class (sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound 0)) k j] (l : j ≤ 9 := by decide) :
    sc_reaches_class (sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound (i + 1))) k 0 := ⟨((count_in_set (sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound 0)) k 9 l).trans (H.g.le R)).trans ((sc_from_growth H.g b).up (Nat.le_add_left 1 i))⟩
theorem smul_linear_map {B : Subgroup T.G} (c : κ → algebraic_closure_Q_in_C) {f : κ → T.F} {v : κ → ℂ} (h : ∀ i, Val B x (f i) (v i)) :
    Val B x (∑ i, base_ring_to_field_hom T (c i) * f i) ((fun i => (c i : ℂ)) ⬝ᵥ v) := val_phi_finset_sum _ fun i => valuation_multiplicative_frame_derivation_lift (val_of_algebra_map _) (h i)
include H in
open Classical in
theorem spec (h0 : galois_analytic_division_framework m R) (gp : height_growth_structure ξ ε) (hx : a.monotone_predicate_le x) (pb : rho_structure g π) (predicate_from_base_condition : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c)
    {p : (m.κ → ℂ) → ℂ} (hp : hermitian_complex_structure ℂ R p) (h_j_is_prime : ∀ x, T.ev x (m.J a.I) = p (variable_radius_two m x)) (sum_x_coords : coordinate_integrality ℂ R (variable_radius_two m x))
    (r1 : triangular_group_structure ℂ R (variable_radius_two m ξ) (variable_radius_two m ξ)) (t_is_divisible_by_p : triangular_group_structure ℂ R (variable_radius_two m ξ) (variable_radius_two m (g • ξ))) (param_bound : Fintype.card U ≤ R) (base_exp_two_b_pow_b : Fintype.card V ≤ R)
    (obtain_pair : Fintype.card κ ≤ R) {j₀ : Matrix U V T.F} (matrix_compatibility_under_map : ∀ u v, morphism_compatibility_structure R m a (fun _ => True) (j₀ u v)) {k : κ → T.F}
    (rk : triangular_group_structure ℂ R (variable_radius_two m ξ) (ε ∘ k)) {C : Matrix U V ℂ → Prop} {Q : (growth_bound_structure n → Matrix U V ℂ) × (κ → ℂ) → Prop} (discriminant_of_z : complex_invariance R C) (directional_log_derivative : complex_invariance R Q)
    (hC : ∀ v : Matrix U V ℂ, (∀ u i, Val ⊥ x (j₀ u i) (v u i)) → C v)
    (hQ : ∀ x (w : growth_bound_structure n → Matrix U V ℂ) k', (∀ o u i, Val ⊥ x (operator_selector π a.d o (j₀ u i)) (w o u i)) → (∀ i, Val ⊥ x (k i) (k' i)) → Q (w, k')) :
    ∃ j : Matrix U V T.F, (∃ v : Matrix U V ℂ, (∀ u i, Val m.Γ x (j u i) (v u i)) ∧ C v) ∧
      Q (fun o => (j.map (operator_selector π a.d o)).map ε, ε ∘ k) ∧ triangular_group_structure ℂ (F^[17] R) (variable_radius_two m ξ) (j.map ε) := by
  have b := h0.1
  have u0 := fun i => (sc_from_growth H.g b).up (Nat.zero_le i)
  have := fun i => H.alternating_form.sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound i)
  have := d_scaler_nonzero H b h0.2.1
  have := d_scaler_nonzero H b h0.2.2.2.1
  have := d_scaler_nonzero H b h0.2.2.2.2.1
  have := d_scaler_nonzero H b (a.hn.trans_le h0.2.2.2.1)
  have := d_scaler_nonzero H b le_rfl
  have := d_scaler_nonzero H b param_bound
  have := d_scaler_nonzero H b base_exp_two_b_pow_b
  have := d_scaler_nonzero H b obtain_pair
  have valuation_of_prime_power_times_element := fun i => sum_cubic_bound H b (Fintype.card (spanning_communicator_condition m.κ R (T.k * (T.n + 1) + 2))) i
  have theta_specialization := have := sum_cubic_bound H b (T.k * (T.n + 1) + 2) 0; relation_conjugation_transfer (sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound (0 + 1))) (d := T.k * (T.n + 1) + 2) (a.I 0) hp
  obtain ⟨φ, v1, v2⟩ := effective_nullstellensatz_matrix_factorization_valuation_bounds a hx R h_j_is_prime
  choose c hc using fun u i => v2 _ (matrix_compatibility_under_map u i)
  have analytic_closure : a.monotone_predicate_le ξ := one_smul T.G ξ ▸ membership_transfer_jacobson_ring_boundedness a gp.1 hx 1
  have q_bracket_bound := definable_x H b 1 theta_specialization (function_space_dimension_bound h0.2.1) (boundedness_monotone_in_radius r1 (u0 _))
  have pm_identity := definable_x H b 1 theta_specialization (function_space_dimension_bound h0.2.1) (boundedness_monotone_in_radius t_is_divisible_by_p (u0 _))
  have embed_single_coord := sigma_invariant H b 1 theta_specialization fun j => tower_exp_and_integral_bounds.denominator_monotone (sum_x_coords j) (u0 _)
  rw [← funext fun μ => valuation_value_unique_frame_derivation_lift_2 (gp.2 _) (P.val_monotone_subgroup (v1 ξ analytic_closure μ))] at q_bracket_bound
  rw [← funext fun μ => valuation_value_unique_frame_derivation_lift_2 (gp.2 _) ((predicate_from_base_condition _ _ _).2 (P.val_monotone_subgroup (v1 _ (membership_transfer_jacobson_ring_boundedness a gp.1 hx g) μ)))] at pm_identity
  generalize map_submodule_by_linear R (T.k * (T.n + 1) + 2) (a.I 0) p = mv at *
  obtain ⟨S, product_distribution_via_fin, h_scaled_bound_3, e2_matrix_product⟩ := H.drop_prefix_x T m _ (monotone_in_ring_extension h0 (u0 7)) ξ ε gp _ (Sum.elim (fun o : growth_bound_structure n × _ => operator_selector π a.d o.1 (φ o.2)) k)
    (((count_in_set (sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound (0 + 1))) _ 9).trans (bound_A_by_F H b 1 9)).trans (sc_from_growth H.g b).up) (sparse_quadratic_pointwise_iff.2 (by
      rintro (⟨(_ | _) | i, μ⟩ | i)
      exacts [boundedness_monotone_in_radius (sparse_quadratic_pointwise_iff.1 q_bracket_bound μ) (sc_from_growth H.g b).up, boundedness_monotone_in_radius (sparse_quadratic_pointwise_iff.1 pm_identity μ) (sc_from_growth H.g b).up, boundedness_monotone_in_radius (H.gamma_existence_2 T m _ (monotone_in_ring_extension h0 (u0 _)) ξ ε gp n a i _ analytic_closure
        (sparse_quadratic_pointwise_iff.1 q_bracket_bound μ)) ((sc_from_growth H.g b).bounded_succ_instance 6).ge, boundedness_monotone_in_radius (sparse_quadratic_pointwise_iff.1 rk i) (u0 _)]))
  have D := bounded_complexity_composite_predicate (sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound (7 + 1))) (K.P.approx_relation_monotone_approximation_and_algebraic_transfer discriminant_of_z (u0 _)) (K.P.approx_relation_monotone_approximation_and_algebraic_transfer directional_log_derivative (u0 _)) (K.P.approx_relation_monotone_approximation_and_algebraic_transfer product_distribution_via_fin ((sc_from_growth H.g b).bounded_succ_instance 7).ge)
  obtain ⟨y, ⟨one_le_y_x, y2⟩, ry⟩ := (H.wi _ _ _ ((sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound 8)).f_preserves_bound 30) (sc_reaches_class.b_matrix_equality_from_gamma D.c).le (sc_reaches_class.r D.c).le _ D.h () (mv (variable_radius_two m x))
    (fun u i μ => (c u i μ : ℂ)) ⟨hC _ fun u i => hc u i ▸ smul_linear_map _ fun μ => P.val_monotone_subgroup (v1 x hx μ), fun v boolean_component_weight => by
      obtain ⟨x', h⟩ := e2_matrix_product v boolean_component_weight
      refine hQ x' _ _ (fun o u i => ?_) fun i => h (.inr i)
      rw [hc, ring_hom_val_linear_combination a pb]
      exact smul_linear_map _ fun μ => h (.inl (o, μ))⟩).1
  have ay : coordinate_integrality ℂ ((sc_from_growth H.g b).tower_10_pow_100 (8 + 4)) y := fun j => tower_exp_and_integral_bounds.denominator_monotone (H.height_zero_real.1 _ _ _ ((sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound 8)).f_preserves_bound 32)
    ((sc_reaches_class.b_matrix_equality_from_gamma D.c).le.trans (tower_exp_and_integral_bounds.tower_index_monotone (by omega) _)) ((sc_reaches_class.r D.c).le.trans (tower_exp_and_integral_bounds.tower_index_monotone (by omega) _)) _ y
    (fun j => tower_exp_and_integral_bounds.denominator_monotone (embed_single_coord j) (((sc_from_growth H.g b).up (j := 8)).trans (tower_exp_and_integral_bounds.bound_A_monotone 32 _))) ry j) (bound_A_by_F H b 8 33)
  obtain ⟨c', rfl⟩ : ∃ c' : U → V → _ → algebraic_closure_Q_in_C, y = fun u i μ => (c' u i μ : ℂ) := ⟨fun u i μ => ⟨y u i μ, mem_algebraicClosure_iff.2
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((ay (u, i, μ, ())).imp fun _ h => ⟨h.1, h.2.2.2⟩))⟩, rfl⟩
  have e : ∀ o, ((of fun u i => ∑ μ, base_ring_to_field_hom T (c' u i μ) * φ μ).map (operator_selector π a.d o)).map ε =
      of fun u i => (fun μ => (c' u i μ : ℂ)) ⬝ᵥ fun μ => ε (operator_selector π a.d o (φ μ)) := fun o => Matrix.ext fun u i =>
    (congrArg ε (ring_hom_val_linear_combination a pb o _ _)).trans (valuation_value_unique_frame_derivation_lift_2 (gp.2 _) (smul_linear_map _ fun _ => gp.2 _))
  refine ⟨_, ⟨_, fun u i => smul_linear_map _ (v1 x hx), one_le_y_x⟩, funext e ▸ y2 _ h_scaled_bound_3, ?_⟩
  have : algebraic_element ℂ (sc_from_ack_two ((sc_from_growth H.g b).f_preserves_bound (11 + 1))) (fun u i μ => (c' u i μ : ℂ)) 0 := ⟨ay⟩
  have := definable_x H b (11 + 1) (bounded_complexity_matrix_vector_product _ fun u i μ => (c' u i μ : ℂ)) (function_space_dimension_bound h0.2.1) (boundedness_monotone_in_radius q_bracket_bound ((sc_from_growth H.g b).up (i := 1 + 5)))
  exact (congrArg _ (e (.inl false))).mpr this

theorem hensel_lemma_style {I : separating_model_data U n N} {A : Type} [Field A] (i : T.F →+* A) {w : growth_bound_structure n → Matrix U (Fin N) T.F} {k : coefficient_sum_type U n → T.F}
    {w' : growth_bound_structure n → Matrix U (Fin N) ℂ} {k' : coefficient_sum_type U n → ℂ} (hw : ∀ o u i, Val ⊥ x (w o u i) (w' o u i)) (hk : ∀ i, Val ⊥ x (k i) (k' i))
    (d : ∀ b, ¬((w' (.inl b)).submatrix I.β id).det = 0)
    (h : (∀ b, ¬(((w (.inl b)).map i).submatrix I.β id).det = 0) → ∃ Γ e, matrix_system_scalar I (fun o => (w o).map i) (i ∘ k) Γ e) :
    (∃ Γ e, matrix_system_scalar I w' k' Γ e) ∧ ∃ (Γ : Fin n → sq_matrix N (val_subring T ⊥ x)) (e Z : sq_matrix N (val_subring T ⊥ x)),
      matrix_system_scalar I w k (fun i => (Γ i).map (↑)) (e.map (↑)) ∧ Z.map (↑) * (w (.inl false)).submatrix I.β id = 1 := by
  obtain ⟨w, rfl⟩ : ∃ w₀ : growth_bound_structure n → Matrix U (Fin N) (val_subring T ⊥ x), w = fun o => (w₀ o).map (val_subring T ⊥ x).subtype :=
    ⟨fun o u i => ⟨_, _, hw o u i⟩, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k₀ : coefficient_sum_type U n → val_subring T ⊥ x, k = (val_subring T ⊥ x).subtype ∘ k₀ := ⟨fun i => ⟨_, _, hk i⟩, rfl⟩
  obtain rfl : w' = fun o => (w o).map (val_ring_hom T ⊥ x) := funext fun o => Matrix.ext fun u i => valuation_value_unique_frame_derivation_lift_2 (hw o u i) (val_ring_hom_spec _)
  obtain rfl : k' = val_ring_hom T ⊥ x ∘ k := funext fun i => valuation_value_unique_frame_derivation_lift_2 (hk i) (val_ring_hom_spec _)
  have u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det := fun b =>
    have z := ((val_ring_hom T ⊥ x).map_det ((w (.inl b)).submatrix I.β id)).trans_ne (d b)
    .of_mul_eq_one ⟨_, _, val_inv_frame_derivation_lift_3 (val_ring_hom_spec _) z⟩ (Subtype.ext (mul_inv_cancel₀ fun e => z (by
      rw [show ((w (.inl b)).submatrix I.β id).det = 0 from Subtype.ext e, map_zero])))
  obtain ⟨Γ, e, E⟩ := teichmuller_downward (i.comp (val_subring T ⊥ x).subtype) (i.injective.comp Subtype.val_injective) u (h fun b =>
    ((i.comp (val_subring T ⊥ x).subtype).map_det ((w (.inl b)).submatrix I.β id)).symm.trans_ne ((u b).map _).ne_zero)
  exact ⟨⟨_, _, E.map _⟩, Γ, e, _, E.map (val_subring T ⊥ x).subtype, (Matrix.map_mul (f := (val_subring T ⊥ x).subtype)).symm.trans
    ((congrArg (·.map (val_subring T ⊥ x).subtype) (nonsing_inv_mul _ (u false))).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
theorem valuation_of_t_element (h : a.monotone_predicate_le x) (b : Fin n) : Val m.Γ x (a.t b) (variable_radius_two m x (a.I (b.cast a.hn).succ) / variable_radius_two m x (a.I 0)) :=
  have z := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨1, _, P.z_in_gamma_invariant _, _, P.z_in_gamma_invariant _, m.integer_matrix_one _, m.integer_matrix_one _, z, by rw [(a.ht b).1, div_mul_cancel₀ _ (nonzero_eval_implies_nonzero_embedding z)], div_mul_cancel₀ _ z⟩
theorem exists_compatible_epsilon (h : field_data ξ) : ∃ ε, height_growth_structure ξ ε := by
  have l : ∀ f, f ∈ val_subring T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.range_characterization_of_embedding _).1 ⟨f, rfl⟩
    obtain rfl | z := eq_or_ne q 0
    · rw [map_zero, div_zero, map_eq_zero] at e
      exact e ▸ zero_mem _
    have y := (map_ne_zero_iff _ h).2 z
    exact ⟨_, j, p, valuation_set_bot_trivial _, q, valuation_set_bot_trivial _, dp, dq, y, by rw [e, div_mul_cancel₀ _ (nonzero_eval_implies_nonzero_embedding y)], div_mul_cancel₀ _ y⟩
  exact ⟨(val_ring_hom T ⊥ ξ).comp ((RingHom.id _).codRestrict _ l), h, fun f => val_ring_hom_spec ⟨f, l f⟩⟩
theorem monomial_integral_element_bounds {A : Type} [CommRing A] (b : 1 ≤ R) (ν : κ →₀ ℕ) (z : ℤ) (l : ν.sum (fun _ => id) ≤ 1) (h : |z| ≤ 1) :
    analytic_path_structure R (MvPolynomial.monomial ν (z : A)) := by
  classical
  have c : ∀ z : ℤ, |z| ≤ 1 → vanishing_ideal_cone_geometry R (z : A) := fun z h => ⟨_, Polynomial.X_sub_C_ne_zero z,
    (Polynomial.natDegree_X_sub_C_le _).trans b, fun i => le_trans (by
      rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, h, -eq_intCast]) (Nat.one_le_cast.2 b), by simp⟩
  refine ⟨((MvPolynomial.totalDegree_monomial_le _ _).trans l).trans b, fun ν' => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [c z h, Int.cast_zero (R := A) ▸ c 0 (by simp)]
theorem z_element_bounded_degree (b : 1 ≤ R) (i : m.κ) : bounded_moment_condition m R (m.z i) := by
  refine ⟨_, Polynomial.monic_X_sub_C (m.z i), (Polynomial.natDegree_X_sub_C_le _).trans b, fun k => ?_, by simp⟩
  rcases k with _ | _ | k
  · refine ⟨_, monomial_integral_element_bounds b (.single i 1) (-1) (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, map_intCast]
    simp
  · refine ⟨_, monomial_integral_element_bounds b 0 1 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp
  · refine ⟨_, monomial_integral_element_bounds b 0 0 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp [Polynomial.coeff_X]
theorem short_list_embedding : ∀ w : List (Fin n), w.length ≤ 3 → ∀ b, ∃ u : boolean_formula n, log_ratio_expr u = w ∧ u.2 = b
  | [], _, b => ⟨(![none, none, none], b), by simp [log_ratio_expr], rfl⟩
  | [i], _, b => ⟨(![some i, none, none], b), by simp [log_ratio_expr], rfl⟩
  | [i, j], _, b => ⟨(![some i, some j, none], b), by simp [log_ratio_expr], rfl⟩
  | [i, j, k], _, b => ⟨(![some i, some j, some k], b), by simp [log_ratio_expr], rfl⟩
  | _ :: _ :: _ :: _ :: _, h, _ => by simp only [List.length_cons] at h; omega
theorem empty_list_extraction (b : Fin n) : log_ratio_expr (fun _ => none, b) = [] := by simp [log_ratio_expr]
theorem derivation_orbit_set {A : Type} [CommRing A] (Q : subspace_data_structure A N n) {j : Matrix (boolean_formula n) (Fin N) A} (z : ∀ b, Q.l b = j (fun _ => none, b))
    (h : ∀ i u u', log_ratio_expr u' = i :: log_ratio_expr u ∧ u'.2 = u.2 → (j * Q.Γ i + j.map (Q.d i)) u = j u') (u : boolean_formula n) : Q.cons_vector (log_ratio_expr u) u.2 = j u := by
  induction e : log_ratio_expr u generalizing u with
  | nil =>
    refine (z _).trans (congrArg j (Prod.ext (funext fun i => ?_) rfl))
    cases q : u.1 i with
    | none => rfl
    | some k => exact absurd (e ▸ show k ∈ log_ratio_expr u from List.mem_filterMap.2 ⟨some k, List.mem_ofFn.2 ⟨i, q⟩, rfl⟩) List.not_mem_nil
  | cons i w ih =>
    have l : (log_ratio_expr u).length ≤ 3 := (List.length_filterMap_le _ _).trans_eq List.length_ofFn
    obtain ⟨u', rfl, p⟩ := short_list_embedding w (by rw [e, List.length_cons] at l; omega) u.2
    rw [← h i u' u ⟨e, p.symm⟩, ← p]
    exact (congrArg (fun r => Q.d i ∘ r + r ᵥ* Q.Γ i) (ih u' rfl)).trans (add_comm _ _)
theorem theta_fixed_points_exist {A : Type} [CommRing A] (σ : A →+* A) {Z B Γ : sq_matrix N A} (z : Z * B = 1) (b : B.map σ = B) (h : (B * Γ).map σ = B * Γ) :
    Γ.map σ = Γ := by
  rw [Matrix.map_mul, b] at h
  exact (IsUnit.of_mul_eq_one_right _ z).mul_left_cancel h
end
end fast_growing_bounds_algebraic.C.J
