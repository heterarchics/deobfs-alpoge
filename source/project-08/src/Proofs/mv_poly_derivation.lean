module
public import Proofs.witt_kahler_derivation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open MvPolynomial Finset

namespace coefficientwise_derivations

section good_hypothesis

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

def coeffwise_derivative (d : Derivation k L L) (p : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ β ∈ p.support, monomial β (d (p.coeff β))

theorem derivation_mv_poly_coeff (d : Derivation k L L) (p : MvPolynomial σ L) (γ : σ →₀ ℕ) :
    (coeffwise_derivative d p).coeff γ = d (p.coeff γ) := by
  classical
  rw [coeffwise_derivative, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem derivation_mv_poly_additive (d : Derivation k L L) (p q : MvPolynomial σ L) :
    coeffwise_derivative d (p + q) = coeffwise_derivative d p + coeffwise_derivative d q := by
  ext γ; simp [derivation_mv_poly_coeff]

theorem derivation_mv_poly_smul (d : Derivation k L L) (c : k) (p : MvPolynomial σ L) :
    coeffwise_derivative d (c • p) = c • coeffwise_derivative d p := by
  ext γ; simp [derivation_mv_poly_coeff]

theorem derivation_mv_poly_constant (d : Derivation k L L) (c : L) :
    coeffwise_derivative d (C c : MvPolynomial σ L) = C (d c) := by
  classical
  ext γ; simp only [derivation_mv_poly_coeff, coeff_C]; split_ifs <;> simp

theorem derivation_mv_poly_leibniz_const (d : Derivation k L L) (c : L) (p : MvPolynomial σ L) :
    coeffwise_derivative d (C c * p) = C (d c) * p + C c * coeffwise_derivative d p := by
  ext γ; simp [derivation_mv_poly_coeff, coeff_C_mul, Derivation.leibniz]; ring

theorem extend_derivation_X_mul (d : Derivation k L L) (i : σ) (p : MvPolynomial σ L) :
    coeffwise_derivative d (X i * p) = X i * coeffwise_derivative d p := by
  classical
  ext γ; simp only [derivation_mv_poly_coeff, coeff_X_mul']; split_ifs <;> simp

theorem extend_derivation_leibniz (d : Derivation k L L) (p q : MvPolynomial σ L) :
    coeffwise_derivative d (p * q) = p * coeffwise_derivative d q + q * coeffwise_derivative d p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [derivation_mv_poly_leibniz_const, derivation_mv_poly_constant]; ring
  | add p₁ p₂ h₁ h₂ => rw [add_mul, derivation_mv_poly_additive, derivation_mv_poly_additive, h₁, h₂]; ring
  | mul_X p i h =>
    rw [show p * X i * q = X i * (p * q) by ring, extend_derivation_X_mul, h, mul_comm p (X i), extend_derivation_X_mul]
    ring

theorem extend_derivation_one (d : Derivation k L L) : coeffwise_derivative d (1 : MvPolynomial σ L) = 0 := by
  rw [← C_1, derivation_mv_poly_constant, Derivation.map_one_eq_zero, C_0]

theorem iterate_derivation_sum (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) {A : Type} (s : Finset A)
    (g : A → MvPolynomial σ L) : δ^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, δ^[n] (g a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem iterate_derivation_product_leibniz (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p q : MvPolynomial σ L) :
    δ^[n] (p * q) = ∑ nat_log_eval ∈ antidiagonal n, n.choose nat_log_eval.1 • (δ^[nat_log_eval.1] p * δ^[nat_log_eval.2] q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := MvPolynomial σ L) (fun i j => δ^[i] p * δ^[j] q) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_add,
      sum_add_distrib, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun nat_log_eval hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

def divided_power_derivation_coefficientwise_derivations (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p : MvPolynomial σ L) :
    MvPolynomial σ L :=
  ((n.factorial : L)⁻¹) • δ^[n] p

theorem factorial_binomial_identity_coefficientwise_derivations [CharZero L] {n i j : ℕ} (h : i + j = n) :
    (n.factorial : L)⁻¹ * (n.choose i : L) = (i.factorial : L)⁻¹ * (j.factorial : L)⁻¹ := by
  subst h
  have e := congrArg (Nat.cast (R := L)) (Nat.add_choose_mul_factorial_mul_factorial j i)
  rw [add_comm j i] at e
  push_cast at e
  have hi : (i.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hn : ((i + j).factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
  rw [← e]; ring

theorem divided_power_derivation_mul [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ)
    (p q : MvPolynomial σ L) :
    divided_power_derivation_coefficientwise_derivations δ n (p * q) = ∑ nat_log_eval ∈ antidiagonal n, divided_power_derivation_coefficientwise_derivations δ nat_log_eval.1 p * divided_power_derivation_coefficientwise_derivations δ nat_log_eval.2 q := by
  rw [divided_power_derivation_coefficientwise_derivations, iterate_derivation_product_leibniz, Finset.smul_sum]
  refine sum_congr rfl fun nat_log_eval hij => ?_
  rw [divided_power_derivation_coefficientwise_derivations, divided_power_derivation_coefficientwise_derivations, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul L, smul_smul,
    factorial_binomial_identity_coefficientwise_derivations (mem_antidiagonal.1 hij)]

theorem divided_power_derivation_one (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) :
    divided_power_derivation_coefficientwise_derivations δ n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [divided_power_derivation_coefficientwise_derivations]
  | succ n =>
    rw [divided_power_derivation_coefficientwise_derivations, Function.iterate_succ_apply, Derivation.map_one_eq_zero, iterate_map_zero, smul_zero]
    simp

def taylor_ring_hom [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) :
    L →+* PowerSeries (MvPolynomial σ L) where
  toFun f := PowerSeries.mk fun m => divided_power_derivation_coefficientwise_derivations δ m (C f)
  map_one' := by ext m; simp [divided_power_derivation_one, PowerSeries.coeff_one]
  map_mul' f g := by ext m; simp [PowerSeries.coeff_mul, divided_power_derivation_mul]
  map_zero' := by ext m; simp [divided_power_derivation_coefficientwise_derivations]
  map_add' f g := by ext m; simp [divided_power_derivation_coefficientwise_derivations, iterate_map_add]

theorem exp_derivation_coeff [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (f : L) (m : ℕ) :
    PowerSeries.coeff m (taylor_ring_hom δ f) = divided_power_derivation_coefficientwise_derivations δ m (C f) :=
  PowerSeries.coeff_mk m fun m => divided_power_derivation_coefficientwise_derivations δ m (C f)

theorem extend_derivation_preserves_homogeneous (d : Derivation k L L) {p : MvPolynomial σ L} {n : ℕ} (hp : p.IsHomogeneous n) :
    (coeffwise_derivative d p).IsHomogeneous n := by
  intro γ hγ
  rw [derivation_mv_poly_coeff] at hγ
  exact hp fun h => hγ (by rw [h, map_zero])

theorem perm_index_sum_identity (D : ℕ) (τ : Equiv.Perm (Fin D)) : ∑ i, ((τ i : ℕ) + i + 1) = D ^ 2 := by
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp τ (fun i : Fin D => (i : ℕ)),
    Fin.sum_univ_eq_sum_range (fun i => i) D]
  have := Finset.sum_range_id_mul_two D
  cases D with
  | zero => simp
  | succ D => simp at this ⊢; nlinarith

theorem homogeneous_sequence_sum_homogeneous {c : ℕ → MvPolynomial σ L} (hc : ∀ m, (c m).IsHomogeneous m) (D : ℕ) :
    (hankel_determinant c D).IsHomogeneous (D ^ 2) := by
  rw [hankel_determinant, Matrix.det_apply, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  rw [mem_homogeneousSubmodule, ← perm_index_sum_identity D τ]
  exact IsHomogeneous.prod _ _ _ fun i _ => hc _

variable (F : IntermediateField k L)

theorem power_series_map_range_membership (p : MvPolynomial σ L) :
    p ∈ (MvPolynomial.map (algebraMap F L)).range ↔ ∀ β, p.coeff β ∈ F := by
  constructor
  · rintro ⟨q, rfl⟩ β
    rw [coeff_map]
    exact (q.coeff β).2
  · intro h
    have := (mem_range_map_iff_coeffs_subset (f := algebraMap F L) (x := p)).2 fun c hc => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h β⟩, rfl⟩
    exact this

theorem homogeneous_sequence_sum_in_range {c : ℕ → MvPolynomial σ L} (hc : ∀ m, c m ∈ (MvPolynomial.map (algebraMap F L)).range) (D : ℕ) :
    hankel_determinant c D ∈ (MvPolynomial.map (algebraMap F L)).range := by
  rw [hankel_determinant, Matrix.det_apply]
  refine Subring.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subring.prod_mem _ fun i _ => hc _) _


variable [Fintype σ]

def pd_sum_derivation (d : σ → Derivation k L L) : Derivation k (MvPolynomial σ L) (MvPolynomial σ L) where
  toFun p := ∑ a, X a * coeffwise_derivative (d a) p
  map_add' p q := by simp only [derivation_mv_poly_additive, mul_add, sum_add_distrib]
  map_smul' c p := by simp only [derivation_mv_poly_smul, mul_smul_comm, RingHom.id_apply, Finset.smul_sum]
  map_one_eq_zero' := by simp [extend_derivation_one]
  leibniz' p q := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, extend_derivation_leibniz, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem pd_sum_derivation_apply (d : σ → Derivation k L L) (p : MvPolynomial σ L) :
    pd_sum_derivation d p = ∑ a, X a * coeffwise_derivative (d a) p := rfl

theorem extension_derivation_const (d : σ → Derivation k L L) (c : L) :
    pd_sum_derivation d (C c) = ∑ a, X a * C (d a c) := by
  simp only [pd_sum_derivation_apply, derivation_mv_poly_constant]

theorem extension_derivation_var (d : σ → Derivation k L L) (i : σ) : pd_sum_derivation d (X i) = 0 := by
  rw [pd_sum_derivation_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [show (X i : MvPolynomial σ L) = X i * 1 from (mul_one _).symm, extend_derivation_X_mul, extend_derivation_one, mul_zero,
    mul_zero]

theorem extension_derivation_iterate_mul_var (d : σ → Derivation k L L) (i : σ) (n : ℕ) (p : MvPolynomial σ L) :
    (pd_sum_derivation d)^[n] (X i * p) = X i * (pd_sum_derivation d)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
      extension_derivation_var, smul_zero, add_zero, smul_eq_mul]


theorem extension_derivation_derivative_power_series [CharZero L] (d : σ → Derivation k L L) (f : L) :
    PowerSeries.derivative (R := MvPolynomial σ L) (taylor_ring_hom (pd_sum_derivation d) f) =
      ∑ a, PowerSeries.C (X a) * taylor_ring_hom (pd_sum_derivation d) (d a f) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_derivative, map_sum]
  simp only [PowerSeries.coeff_C_mul, taylor_ring_hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  rw [divided_power_derivation_coefficientwise_derivations, Function.iterate_succ_apply, extension_derivation_const, iterate_derivation_sum]
  simp only [extension_derivation_iterate_mul_var, divided_power_derivation_coefficientwise_derivations, Finset.smul_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have hc : ((n : MvPolynomial σ L) + 1) = C ((n : L) + 1) := by simp
  have hn : (n.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hs : ((n : L) + 1) * ((n + 1).factorial : L)⁻¹ = (n.factorial : L)⁻¹ := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [hc, mul_comm, ← smul_eq_C_mul, smul_smul, hs, mul_smul_comm]

theorem extension_derivation_preserves_homogeneity (d : σ → Derivation k L L) {p : MvPolynomial σ L} {n : ℕ}
    (hp : p.IsHomogeneous n) : (pd_sum_derivation d p).IsHomogeneous (n + 1) := by
  rw [pd_sum_derivation_apply]
  refine IsHomogeneous.sum _ _ _ fun a _ => ?_
  rw [add_comm]
  exact (isHomogeneous_X L a).mul (extend_derivation_preserves_homogeneous _ hp)

theorem extension_derivation_iterate_const_homogeneous (d : σ → Derivation k L L) (f : L) (n : ℕ) :
    (divided_power_derivation_coefficientwise_derivations (pd_sum_derivation d) n (C f)).IsHomogeneous n := by
  have h : ((pd_sum_derivation d)^[n] (C f)).IsHomogeneous n := by
    induction n with
    | zero => exact isHomogeneous_C (σ := σ) f
    | succ n ih => rw [Function.iterate_succ_apply']; exact extension_derivation_preserves_homogeneity d ih
  have := (isHomogeneous_C (σ := σ) ((n.factorial : L)⁻¹)).mul h
  rwa [zero_add, ← smul_eq_C_mul] at this


theorem extension_derivation_iterate_const_in_subalgebra (d : σ → Derivation k L L) (hd : ∀ a, ∀ y ∈ F, d a y ∈ F) {f : L} (hf : f ∈ F) (n : ℕ) :
    divided_power_derivation_coefficientwise_derivations (pd_sum_derivation d) n (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
  have hC : ∀ c ∈ F, (C c : MvPolynomial σ L) ∈ (MvPolynomial.map (algebraMap F L)).range :=
    fun c hc => ⟨C ⟨c, hc⟩, map_C _ _⟩
  have h : (pd_sum_derivation d)^[n] (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
    induction n with
    | zero => exact hC f hf
    | succ n ih =>
      rw [Function.iterate_succ_apply', pd_sum_derivation_apply]
      refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ ⟨X a, map_X _ _⟩ ?_
      rw [power_series_map_range_membership]
      intro γ
      rw [derivation_mv_poly_coeff]
      exact hd a _ ((power_series_map_range_membership F _).1 ih γ)
  rw [divided_power_derivation_coefficientwise_derivations, smul_eq_C_mul]
  exact Subring.mul_mem _ (hC _ (inv_mem (natCast_mem F _))) h

end good_hypothesis


section Flow

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι))

theorem x_inl_in (j : 𝓑.witt_polynomial_data_index_type) (f : K) : P.x (.inl j) f ∈ P.sub_2 (Set.range Sum.inl) :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨.inl j, ⟨j, rfl⟩, f, rfl⟩)

theorem derivation_preserves_inl (d : Derivation k P.L P.L)
    (hd : ∀ j f, d (P.x (.inl j) f) ∈ P.sub_2 (Set.range Sum.inl)) {y : P.L}
    (hy : y ∈ P.sub_2 (Set.range Sum.inl)) : d y ∈ P.sub_2 (Set.range Sum.inl) := by
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hy
    exact hd j f
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | inv y hy h =>
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]
    exact neg_mem (mul_mem (pow_mem (inv_mem hy) 2) h)
  | mul y z hy hz h₁ h₂ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy h₂) (mul_mem hz h₁)

theorem pd_preserves_inl (i : 𝓑.witt_polynomial_data_index_type ⊕ ι) {y : P.L} (hy : y ∈ P.sub_2 (Set.range Sum.inl)) :
    P.pd i y ∈ P.sub_2 (Set.range Sum.inl) := by
  refine derivation_preserves_inl P _ (fun j f => ?_) hy
  rw [P.pd_diagonal]
  split_ifs with h
  · subst h; exact x_inl_in P j _
  · exact zero_mem _

theorem matrix_inverse_entry_in (a j : 𝓑.witt_polynomial_data_index_type) :
    (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ a j ∈ P.sub_2 (Set.range Sum.inl) := by
  let M : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type (P.sub_2 (Set.range Sum.inl)) :=
    Matrix.of fun j b => ⟨one_point_coords P (.inl j) b, x_inl_in P j _⟩
  have hM : (Matrix.of fun j b => one_point_coords P (.inl j) b) = (algebraMap _ P.L).mapMatrix M := by ext; rfl
  rw [hM, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv', ← map_inv₀, ← map_mul]
  exact (M.det⁻¹ * M.adjugate a j).2

theorem preserves_inl (a : 𝓑.witt_polynomial_data_index_type) {y : P.L} (hy : y ∈ P.sub_2 (Set.range Sum.inl)) :
    derived_automorphism P a y ∈ P.sub_2 (Set.range Sum.inl) := by
  simp only [derived_automorphism, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  refine sum_mem fun j _ => ?_
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_mem (matrix_inverse_entry_in P a j) (pd_preserves_inl P _ hy)

theorem in_inl (e : ℕ) : characteristic_polynomial_value P e ∈ P.sub_2 (Set.range Sum.inl) :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (x_inl_in P j _)

end Flow

end coefficientwise_derivations

open coefficientwise_derivations in
theorem namespace_heights_valuations_kahler : coefficientwise_derivations := by
  intro k K _ _ _ 𝓑 ι _ P
  refine ⟨⟨taylor_ring_hom (pd_sum_derivation (derived_automorphism P)), fun f m => exp_derivation_coeff _ f m,
    fun f => extension_derivation_derivative_power_series (derived_automorphism P) f⟩, fun e D => ⟨?_, fun β => ?_⟩⟩
  · exact homogeneous_sequence_sum_homogeneous (fun m => extension_derivation_iterate_const_homogeneous (derived_automorphism P) _ m) D
  · have hf : characteristic_polynomial_value P e / characteristic_polynomial_value P 0 ∈ P.sub_2 (Set.range Sum.inl) := div_mem (in_inl P e) (in_inl P 0)
    exact (power_series_map_range_membership _ _).1
      (homogeneous_sequence_sum_in_range _ (fun m => extension_derivation_iterate_const_in_subalgebra _ (derived_automorphism P) (fun a _ hy => preserves_inl P a hy) hf m) D) β

end valuation_height_bounds_4.heights_valuations_kahler
