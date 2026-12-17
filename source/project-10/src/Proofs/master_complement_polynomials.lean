module
public import Proofs.auxiliary_data_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence
open entropy_decomposition_determinant MvPolynomial bounded_height_framework.height_bound_implications.Core

variable {γ Φ B : Type} {s A : ℕ}

def variable_inclusion_ring_hom (γ B : Type) (s A : ℕ) :
    MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ index_tuple B s A × Bool)) ℤ :=
  (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ index_tuple B s A × Bool)) ℤ).toRingHom

def positive_variable (g : index_tuple B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ index_tuple B s A × Bool)) ℤ :=
  X (.inr (.inr (g, false)))

def negative_variable (g : index_tuple B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ index_tuple B s A × Bool)) ℤ :=
  X (.inr (.inr (g, true)))

open Classical in
def product_over_other_variables [Fintype B] (E : ℕ) (f : index_tuple B s A) :
    MvPolynomial (γ ⊕ (Fin s ⊕ index_tuple B s A × Bool)) ℤ :=
  ∏ g ∈ Finset.univ.erase f, (positive_variable g * negative_variable g) ^ E

open Classical in
theorem full_product_decomposition [Fintype B] (E : ℕ) (f : index_tuple B s A) :
    (positive_variable f * negative_variable f : MvPolynomial (γ ⊕ (Fin s ⊕ index_tuple B s A × Bool)) ℤ) ^ E * product_over_other_variables E f =
      ∏ g, (positive_variable g * negative_variable g) ^ E := by
  unfold product_over_other_variables
  exact Finset.mul_prod_erase _ (fun g => (positive_variable g * negative_variable g) ^ E) (Finset.mem_univ f)

def master_polynomial [Fintype B] (𝓜 : auxiliary_structure_system_frame γ s Φ B) (A l E : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ index_tuple B s A × Bool)) ℤ :=
  variable_inclusion_ring_hom γ B s A 𝓜.dl ^ (l + 1) * ∏ g, (positive_variable g * negative_variable g) ^ E

def complement_polynomial [Fintype B] (𝓜 : auxiliary_structure_system_frame γ s Φ B) (A l E : ℕ) (f : index_tuple B s A) (j a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ index_tuple B s A × Bool)) ℤ :=
  variable_inclusion_ring_hom γ B s A 𝓜.dl ^ (l + 1 - j) * product_over_other_variables E f * positive_variable f ^ (E - a) * negative_variable f ^ (E - b)

theorem master_complement_product_identity [Fintype B] (𝓜 : auxiliary_structure_system_frame γ s Φ B) (A l E : ℕ) (f : index_tuple B s A) {j a b : ℕ}
    (hj : j ≤ l + 1) (ha : a ≤ E) (hb : b ≤ E) :
    variable_inclusion_ring_hom γ B s A 𝓜.dl ^ j * positive_variable f ^ a * negative_variable f ^ b * complement_polynomial 𝓜 A l E f j a b =
      master_polynomial 𝓜 A l E := by
  rw [master_polynomial, ← full_product_decomposition E f, complement_polynomial, mul_pow,
    ← pow_mul_pow_sub (variable_inclusion_ring_hom γ B s A 𝓜.dl) hj,
    ← pow_mul_pow_sub (positive_variable f : MvPolynomial (γ ⊕ (Fin s ⊕ index_tuple B s A × Bool)) ℤ) ha,
    ← pow_mul_pow_sub (negative_variable f : MvPolynomial (γ ⊕ (Fin s ⊕ index_tuple B s A × Bool)) ℤ) hb]
  ring

theorem eval_inclusion_ignores_extra_vars (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ index_tuple B s A × Bool → S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mv_eval_with_integer_and_ring_vars κ x (variable_inclusion_ring_hom γ B s A P) = mv_eval_with_integer_and_ring_vars κ (fun i => x (.inl i)) P := by
  show eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) x) (rename (Sum.map id Sum.inl) P) =
    eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) fun i => x (.inl i)) P
  rw [eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem eval_positive_variable (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ index_tuple B s A × Bool → S)
    (g : index_tuple B s A) : mv_eval_with_integer_and_ring_vars κ x (positive_variable g) = x (.inr (g, false)) :=
  eval₂_X _ _ _

theorem eval_negative_variable (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ index_tuple B s A × Bool → S)
    (g : index_tuple B s A) : mv_eval_with_integer_and_ring_vars κ x (negative_variable g) = x (.inr (g, true)) :=
  eval₂_X _ _ _

section
variable {γ ι S : Type} [CommRing S] (κ : γ → ℤ) (x : ι → S) (Θ : S)

theorem eval_polynomial_multiplicativity (a b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_mod_p κ x Θ (a * b) = eval_mod_p κ x Θ a * eval_mod_p κ x Θ b :=
  Polynomial.eval₂_mul _ _

theorem eval_const_polynomial_eq_eval_mv (r : MvPolynomial (γ ⊕ ι) ℤ) : eval_mod_p κ x Θ (Polynomial.C r) = mv_eval_with_integer_and_ring_vars κ x r :=
  Polynomial.eval₂_C _ _

theorem eval_polynomial_X_eq_theta : eval_mod_p κ x Θ (Polynomial.X : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) = Θ :=
  Polynomial.eval₂_X _ _

theorem eval_polynomial_pow (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (n : ℕ) :
    eval_mod_p κ x Θ (a ^ n) = eval_mod_p κ x Θ a ^ n :=
  Polynomial.eval₂_pow _ _ _
end

theorem eval_map_ring_hom_witt_coefficient_bounds (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ index_tuple B s A × Bool → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_mod_p κ x Θ (a.map (variable_inclusion_ring_hom γ B s A)) = eval_mod_p κ (fun i => x (.inl i)) Θ a := by
  unfold eval_mod_p
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun P => eval_inclusion_ignores_extra_vars κ x P

theorem index_tuple.bounded_element_range (f : index_tuple B s A) (i : Fin s) : -(A : ℤ) ≤ f.index_tuple_exponent i ∧ f.index_tuple_exponent i ≤ A :=
  (f.2.2 i).2

theorem index_tuple.weighted_sum_bounded_by_W (l c W : ℕ) (f : index_tuple B s A) : f.index_tuple_weight_bound l c W ≤ W := by
  unfold index_tuple.index_tuple_weight_bound
  split_ifs <;> omega

def construct_monic_system [Fintype B] (𝓜 : auxiliary_structure_system_frame γ s Φ B) (A l c W D₀ : ℕ) (proper_subgroup_existence : index_tuple B s A) :
    auxiliary_data_type γ Φ B s A where
  D := master_polynomial 𝓜 A l (A + W + D₀ + 1)
  W := 𝓜.W.map (variable_inclusion_ring_hom γ B s A)
  y f := Sum.elim
    (fun a => Polynomial.C (complement_polynomial 𝓜 A l (A + W + D₀ + 1) f 1 0 0 * negative_variable f) *
      (𝓜.el a).map (variable_inclusion_ring_hom γ B s A))
    (Sum.elim (fun _ => Polynomial.C (master_polynomial 𝓜 A l (A + W + D₀ + 1) * negative_variable f)) fun i =>
      Polynomial.C (complement_polynomial 𝓜 A l (A + W + D₀ + 1) f 1 (-(f.index_tuple_exponent i + f.sqrt_expression_nr)).toNat 0 *
        positive_variable f ^ (f.index_tuple_exponent i + f.sqrt_expression_nr).toNat) * (𝓜.el (𝓜.inv (𝓜.fr f.1 i))).map (variable_inclusion_ring_hom γ B s A))
  be f := Polynomial.C (complement_polynomial 𝓜 A l (A + W + D₀ + 1) f l (f.index_tuple_weight_bound l c W) D₀) *
    (𝓜.el (𝓜.lattice_elem_from_scalars f.1)).map (variable_inclusion_ring_hom γ B s A) ^ l
  sc_nnreal f o := o.elim 0 fun i => (𝓜.el (𝓜.fr f.1 i)).map (variable_inclusion_ring_hom γ B s A)
  substitution_preserves_property f o := o.elim Polynomial.X fun i => (𝓜.mp (𝓜.fr f.1 i)).map (variable_inclusion_ring_hom γ B s A)
  off_diagonal_block f o := o.elim (Polynomial.C (master_polynomial 𝓜 A l (A + W + D₀ + 1) * positive_variable f)) fun i =>
    Polynomial.C (complement_polynomial 𝓜 A l (A + W + D₀ + 1) f 1 (f.index_tuple_exponent i).toNat 0 * positive_variable f ^ (-f.index_tuple_exponent i).toNat) *
      Polynomial.X
  holds_scheme_height_bounds f := !decide (f.2.1 = 0)
  inf := proper_subgroup_existence
  monic := ⟨𝓜.monic.1.map _, fun f o => by
    cases o with
    | none => exact Polynomial.monic_X
    | some i => exact (𝓜.monic.2 _).map _⟩

theorem exists_valid_auxiliary_main : exists_valid_auxiliary := by
  intro γ Φ B _ s A l c W D₀ 𝓜 proper_subgroup_existence
  refine ⟨construct_monic_system 𝓜 A l c W D₀ proper_subgroup_existence, rfl, ?_⟩
  unfold auxiliary_data_valid
  dsimp only
  refine ⟨fun f => by simp [construct_monic_system], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [construct_monic_system, master_polynomial, map_mul, map_pow, map_prod, eval_inclusion_ignores_extra_vars, eval_positive_variable, eval_negative_variable,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (mv_eval_with_integer_and_ring_vars κ x) (master_complement_product_identity 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eval_inclusion_ignores_extra_vars, eval_positive_variable, eval_negative_variable] at h
    simp only [construct_monic_system, Sum.elim_inl, eval_polynomial_multiplicativity, eval_const_polynomial_eq_eval_mv, eval_map_ring_hom_witt_coefficient_bounds, map_mul, eval_negative_variable]
    linear_combination (x (.inr (f, true)) * eval_mod_p κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [construct_monic_system, Sum.elim_inr, Sum.elim_inl, eval_polynomial_multiplicativity, eval_const_polynomial_eq_eval_mv, map_mul, eval_negative_variable]
  · have he := f.bounded_element_range i
    have h := congrArg (mv_eval_with_integer_and_ring_vars κ x) (master_complement_product_identity 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.index_tuple_exponent i + f.sqrt_expression_nr)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eval_inclusion_ignores_extra_vars, eval_positive_variable, eval_negative_variable] at h
    simp only [construct_monic_system, Sum.elim_inr, eval_polynomial_multiplicativity, eval_const_polynomial_eq_eval_mv, eval_polynomial_pow, eval_map_ring_hom_witt_coefficient_bounds, map_mul, map_pow, eval_positive_variable]
    linear_combination (x (.inr (f, false)) ^ (f.index_tuple_exponent i + f.sqrt_expression_nr).toNat *
      eval_mod_p κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.weighted_sum_bounded_by_W l c W
    have h := congrArg (mv_eval_with_integer_and_ring_vars κ x) (master_complement_product_identity 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.index_tuple_weight_bound l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eval_inclusion_ignores_extra_vars, eval_positive_variable, eval_negative_variable] at h
    simp only [construct_monic_system, eval_polynomial_multiplicativity, eval_const_polynomial_eq_eval_mv, eval_polynomial_pow, eval_map_ring_hom_witt_coefficient_bounds]
    linear_combination (eval_mod_p κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.lattice_elem_from_scalars f.1)) ^ l) * h
  · simp only [construct_monic_system, Option.elim, eval_polynomial_multiplicativity, eval_const_polynomial_eq_eval_mv, map_mul, eval_positive_variable]
  · have he := f.bounded_element_range i
    have h := congrArg (mv_eval_with_integer_and_ring_vars κ x) (master_complement_product_identity 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.index_tuple_exponent i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eval_inclusion_ignores_extra_vars, eval_positive_variable, eval_negative_variable] at h
    simp only [construct_monic_system, Option.elim, eval_polynomial_multiplicativity, eval_const_polynomial_eq_eval_mv, eval_polynomial_X_eq_theta, eval_polynomial_pow, map_mul, map_pow, eval_positive_variable]
    linear_combination (x (.inr (f, false)) ^ (-f.index_tuple_exponent i).toNat * Ξ) * h

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
