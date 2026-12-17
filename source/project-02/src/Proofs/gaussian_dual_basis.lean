import Mathlib.Data.Rat.Star
import Proofs.galois_automorphism_descent
import Proofs.height_extension_invariance
import Proofs.sigma_type_block_decomposition
import Proofs.gaussian_sum_bilinear_identities
import Proofs.adelic_lattice_compat

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M] {E : ℚ →
    alg_closure_Q} {θ : rational_pair_type n → alg_closure_Q}
  {Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)} {e : alg_closure_Q →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (rational_pair_type n)} {R : Finset (rational_pair_type n)} {F : phase_space_pair n → ℂ}

theorem double_rational_integer_iff (t : ℚ) : complex_exponential_factor (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [complex_exponential_factor, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def bilinear_form_from_pair (n : Type) [Fintype n] : rational_pair_type n →ₗ[ℚ] rational_pair_type n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ rational_symplectic_form (fun _ _ _ => by simp [rational_symplectic_form]; ring) (fun _ _ _ => by
    simp [rational_symplectic_form]; ring)
    (fun _ _ _ => by simp [rational_symplectic_form]; ring) (fun _ _ _ => by simp [rational_symplectic_form]; ring)

omit [DecidableEq n] in
theorem bilinear_form_eq_underlying_gaussian_sum_identities (a b : rational_pair_type n) : rational_symplectic_form a b = bilinear_form_from_pair n a b := rfl

theorem integral_pairing_membership {a : rational_pair_type n} (h : ∀ b ∈ integer_lattice_subgroup n,
    ∃ z : ℤ, rational_symplectic_form a b = z) : a ∈ integer_lattice_subgroup n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine integer_valued_iff_components_integer.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [rational_symplectic_form] using h (0, Pi.single i 1) (integer_valued_iff_components_integer.2 ⟨fun _ =>
      ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ :=
      h (Pi.single i 1, 0) (integer_valued_iff_components_integer.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [rational_symplectic_form, neg_eq_iff_eq_neg] using hz⟩

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M] {E : ℚ →
    alg_closure_Q} {θ : rational_pair_type n → alg_closure_Q}
  {Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)} {e : alg_closure_Q →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (rational_pair_type n)} {R : Finset (rational_pair_type n)} {F : phase_space_pair n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure dual_basis_structure_gaussian_sum_identities (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  psi_alpha : ∀ i j, β (u i) (u j) = 0
  psi_beta : ∀ i j, β (v i) (v j) = 0
  matrix_of_pair_index : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem dual_basis_structure_gaussian_sum_identities.linear_independent_preserved (h_deg_preserving : ∀ x y,
    β x y = -β y x) (G : dual_basis_structure_gaussian_sum_identities β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.psi_beta, G.matrix_of_pair_index] using congrArg (fun x => β x (v i)) ha
  · simpa [G.psi_alpha, G.matrix_of_pair_index] using congrArg (β (u i)) ha

theorem dual_basis_structure_gaussian_sum_identities.dual_basis_extension_gaussian_sum_identities (alt : ∀ x y, β x y = -β y x) (nd : ∀ x,
    (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : dual_basis_structure_gaussian_sum_identities β Λ u v) {w : W}
      (hΛ : w ∈ Λ)
    (hw : bilinear_correction β u v w ≠ 0) :
      ∃ u' v' : Option κ → W, dual_basis_structure_gaussian_sum_identities β Λ u' v' := by
  have valuation_one_iff_unit : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.matrix_of_pair_index]; split_ifs <;> simp
  have greedy_orthogonal_outside : ∀ w j, β (bilinear_correction β u v w) (u j) = 0 ∧
    β (bilinear_correction β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [bilinear_correction, LinearMap.sum_apply, G.psi_alpha, G.psi_beta, G.matrix_of_pair_index, valuation_one_iff_unit]
  have smul_2 : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, bilinear_correction β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => smul_2 hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => smul_2 hw (G.mem i).1 (G.mem i).2))
  have hx := greedy_orthogonal_outside w
  have hx' := mem w hΛ
  generalize bilinear_correction β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := greedy_orthogonal_outside y
  have a : β x (bilinear_correction β u v y) = d := by simp [bilinear_correction, hx, y2]
  have hy' := mem y parameter_y_at_least_one
  generalize bilinear_correction β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have swap_fin_two_bounded_poly_construction : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, swap_fin_two_bounded_poly_construction hx, G.psi_alpha]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, swap_fin_two_bounded_poly_construction hy, G.psi_beta]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, swap_fin_two_bounded_poly_construction hy, G.matrix_of_pair_index]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem full_dual_basis_existence [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      dual_basis_structure_gaussian_sum_identities β Λ u v ∧ ∀ w ∈ Λ, bilinear_correction β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      dual_basis_structure_gaussian_sum_identities β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.dual_basis_extension_gaussian_sum_identities alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.linear_independent_preserved alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def prod_basis_construction (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (rational_pair_type n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def bilinear_form_wrapper (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (rational_pair_type n) :=
  LinearMap.mk₂ ℚ rational_symplectic_form (fun _ _ _ => by simp [rational_symplectic_form]; ring) (fun _ _ _ => by
    simp [rational_symplectic_form]; ring)
    (fun _ _ _ => by simp [rational_symplectic_form]; ring) fun _ _ _ => by simp [rational_symplectic_form]; ring

omit [DecidableEq n] in
theorem prod_basis_repr_elim (a : rational_pair_type n) :
    ∀ i, (prod_basis_construction n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [prod_basis_construction]

theorem bilinear_form_basis_evaluation (a : rational_pair_type n) (i : n) :
    rational_symplectic_form a (prod_basis_construction n (.inr i)) = a.1 i ∧
      rational_symplectic_form a (prod_basis_construction n (.inl i)) = -a.2 i := by
  simp [prod_basis_construction, rational_symplectic_form, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem pairing_antisym_gaussian_sum_identities_2 (a b : rational_pair_type n) :
    bilinear_form_wrapper n a b = -bilinear_form_wrapper n b a := by
  simp [bilinear_form_wrapper, rational_symplectic_form, dotProduct_comm]

omit [DecidableEq n] in
theorem mem_integral_lattice_iff_int_repr {a : rational_pair_type n} :
    a ∈ integer_lattice_subgroup n ↔ ∀ i, ∃ z : ℤ, (prod_basis_construction n).repr a i = z := by
  simp [integer_lattice_subgroup, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    prod_basis_repr_elim,
    eq_comm]

theorem basis_in_integral_lattice (i) : prod_basis_construction n i ∈ integer_lattice_subgroup n :=
    mem_integral_lattice_iff_int_repr.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem pairing_integer_on_lattice {a b : rational_pair_type n}
    (ha : a ∈ integer_lattice_subgroup n) (hb : b ∈ integer_lattice_subgroup n) : ∃ z : ℤ, rational_symplectic_form a b = z := by
  choose x hx using mem_integral_lattice_iff_int_repr.1 ha
  choose y hy using mem_integral_lattice_iff_int_repr.1 hb
  simp only [prod_basis_repr_elim] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [rational_symplectic_form, dotProduct, ← hx, ← hy]

theorem pairing_separates_basis {ι : Type} (v : Module.Basis ι ℚ (rational_pair_type n))
    {a : rational_pair_type n} (h : ∀ i, rational_symplectic_form (v i) a = 0) :
    a = 0 := by
  have : (bilinear_form_wrapper n).flip a = 0 := v.ext h
  have k := fun i => (pairing_antisym_gaussian_sum_identities_2 a (prod_basis_construction n i)).trans
    (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (bilinear_form_basis_evaluation a i).1.symm.trans
    ((k _).trans neg_zero))
    (funext fun i =>
      neg_eq_zero.1 ((bilinear_form_basis_evaluation a i).2.symm.trans ((k _).trans neg_zero)))

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M]
  {E : ℚ → alg_closure_Q} {θ : rational_pair_type n → alg_closure_Q} {Φ : field_fixing_subgroup M →* AddMonoid.End
    (rational_pair_type n ⧸ integer_lattice_subgroup n)} {θ' : rational_pair_type n' → alg_closure_Q}
  {Φ' : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n' ⧸ integer_lattice_subgroup n')} {e : alg_closure_Q →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem pairing_antisym_gaussian_sum_identities_3 (a b : rational_pair_type n) :
    rational_symplectic_form a b = -rational_symplectic_form b a := by simp [rational_symplectic_form, dotProduct_comm]

theorem lattice_membership_criterion {l : ℕ} (relative_measure_of_cell_submodule : l ≠ 0) {Q : AddSubgroup (rational_pair_type n)}
    (h : integer_lattice_subgroup n ≤ Q) {x : rational_pair_type n}
    (hx : l • x ∈ integer_lattice_subgroup n) (k : ∀ b ∈ integer_lattice_subgroup n,
      (∀ y ∈ Q, l • y ∈ integer_lattice_subgroup n → ∃ z : ℤ, rational_symplectic_form b y = z) →
      ∃ z : ℤ, rational_symplectic_form x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : rational_pair_type n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 relative_measure_of_cell_submodule
  have key : ∀ y : rational_pair_type n, l • y ∈ integer_lattice_subgroup n →
    (f y = 0 ↔ ∃ z : ℤ, rational_symplectic_form y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := integer_valued_iff_components_integer.1 hy
    choose u hu using h1
    choose v frame_derivative_formula using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace frame_derivative_formula : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (frame_derivative_formula i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : rational_pair_type n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : rational_pair_type n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← frame_derivative_formula] <;>
        field_simp
    have e' : rational_symplectic_form y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [rational_symplectic_form, dotProduct, ← hu, ← frame_derivative_formula, mul_assoc, mul_left_comm]
    have : f y = (rational_symplectic_form y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ integer_lattice_subgroup n → ∃ z : ℤ, rational_symplectic_form (-(l • t), l • s) y = z :=
    fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [pairing_antisym_gaussian_sum_identities_3, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (integral_pairing_membership fun y a =>
    q y (h a) (nsmul_mem a l)) q))

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

end

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.algebraic_height_bounds_2
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M] {e : algebraic_closure_Q_algebraic_height_bounds_4 →+* ℂ} {ε : ℚ →
    algebraic_closure_Q_algebraic_height_bounds_4}

structure shimura_data_gaussian_sum_identities (M : intermediate_field_Q_galois_automorphisms_alg_closure) (e : algebraic_closure_Q_algebraic_height_bounds_4 →+* ℂ) (ε : ℚ →
    algebraic_closure_Q_algebraic_height_bounds_4) (n : Type) [Fintype n] [DecidableEq n] where
  θ : rational_pair_type n → algebraic_closure_Q_algebraic_height_bounds_4
  Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)
  Ω : Matrix n n ℂ
  c : ℂ
  valuation_to_absolute_value_valuation_norm_height_bounds : full_adelic_structure ε θ Φ
  half_dim_intersection : embedding_compatibility_gaussian_sum_identities e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem map_rational_smul_gaussian_sum_identities (t : ℚ) (a : rational_pair_type n) :
    cast_rat_to_real_pair (t • a) = (t : ℝ) • cast_rat_to_real_pair a := by ext <;> simp [cast_rat_to_real_pair]

structure good_lattice_condition (Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n))
    (l : ℕ) (L : AddSubgroup (rational_pair_type n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, rational_symplectic_form a b = z
  le : ∀ a ∈ L, l • a ∈ integer_lattice_subgroup n
  stab_u : ∀ g (a a' : rational_pair_type n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

theorem exists_rational_section (e : alg_closure_Q →+* ℂ) :
    ∃ E : ℚ → alg_closure_Q, ∀ t, e (E t) = complex_exponential_factor t := by
  choose E hE using fun t : ℚ => algebraic_element_in_image_of_e e (algebraic_over_rationals t)
  exact ⟨E, hE⟩

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
open Module Matrix
open scoped InnerProductSpace
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M] {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q}

theorem omega_intertwines_identity : is_linear_period_map Ω Ω (LinearMap.id : rational_pair_type n →ₗ[ℚ] rational_pair_type n) :=
  ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem omega_intertwining_composition {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    {φ : rational_pair_type n →ₗ[ℚ] rational_pair_type n'}
    {ψ : rational_pair_type n' →ₗ[ℚ] rational_pair_type m} (k : is_linear_period_map Ω Ω' φ)
      (k' : is_linear_period_map Ω' W ψ) : is_linear_period_map Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def sigma_component_inclusion (i : ι) : rational_pair_type (m i) →ₗ[ℚ] rational_pair_type (Σ i, m i) where
  toFun a := sigma_component_pair_construction (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

theorem sigma_projection_on_inclusion (i j : ι) (a : rational_pair_type (m j)) :
    sigma_component_linear_map_gaussian_sum_identities i (sigma_component_inclusion j a) = Pi.single (M := fun i => rational_pair_type (m i)) j a i :=
  rfl

theorem block_diagonal_intertwines_projection (i : ι) :
    is_linear_period_map (blockDiagonal' W) (W i) (sigma_component_linear_map_gaussian_sum_identities i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (block_diagonal_orthogonal_component (cast_rat_to_real_pair a) i).symm⟩

theorem block_diagonal_is_linear_period_map (i : ι) :
    is_linear_period_map (W i) (blockDiagonal' W) (sigma_component_inclusion i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i),
      fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (block_diagonal_orthogonal_component (Ω := W) (cast_rat_to_real_pair (sigma_component_inclusion i a)) j) x).trans
      ?_
    exact congrFun (Pi.apply_single (fun j => matrix_to_add_hom (W j)) (fun _ => map_zero _) i a j) x⟩

theorem linear_map_commutes_with_projection_gaussian_sum_identities (y : ∀ i, rational_pair_type (m i) →ₗ[ℚ] rational_pair_type (m i)) (i a) :
    sigma_component_linear_map_gaussian_sum_identities i (block_linear_map_gaussian_sum_identities y a) = y i (sigma_component_linear_map_gaussian_sum_identities i a) := rfl

end

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.algebraic_height_bounds_2
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M] {e : algebraic_closure_Q_algebraic_height_bounds_4 →+* ℂ} {ε : ℚ →
    algebraic_closure_Q_algebraic_height_bounds_4}

theorem good_lattice_condition.convex_set_nat_smul_mem {Φ : field_fixing_subgroup M →* AddMonoid.End
    (rational_pair_type n ⧸ integer_lattice_subgroup n)} {l : ℕ} {L : AddSubgroup (rational_pair_type n)}
    (h : good_lattice_condition Φ l L) {a : rational_pair_type n} (ha : a ∈ integer_lattice_subgroup n) : l • a ∈ L :=
      (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := pairing_integer_on_lattice ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change bilinear_form_wrapper n _ _ = bilinear_form_wrapper n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem good_lattice_condition.exists_linear_equiv_preserving_form_and_subgroup {Φ : field_fixing_subgroup M →* AddMonoid.End
    (rational_pair_type n ⧸ integer_lattice_subgroup n)} {l : ℕ} {L : AddSubgroup (rational_pair_type n)}
    (h : good_lattice_condition Φ l L) : ∃ T : rational_pair_type n ≃ₗ[ℚ] rational_pair_type n,
      (∀ a b, rational_symplectic_form (T a) (T b) = rational_symplectic_form a b) ∧ ∀ a, T a ∈ L ↔
        a ∈ integer_lattice_subgroup n := by
  have hl := h.ne
  have relative_measure_of_cell_submodule : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ integer_lattice_subgroup n, l • a ∈ L := fun _ => h.convex_set_nat_smul_mem
  obtain ⟨κ, _, _, u, v, G, hG⟩ :=
    full_dual_basis_existence (β := bilinear_form_wrapper n) (Λ := L) pairing_antisym_gaussian_sum_identities_2
    (fun x hx =>
    pairing_separates_basis (prod_basis_construction n) fun i => by
      have := hx _ (m _ (basis_in_integral_lattice i))
      rw [map_nsmul, pairing_antisym_gaussian_sum_identities_2] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (prod_basis_construction n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ relative_measure_of_cell_submodule, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (basis_in_integral_lattice i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.linear_independent_preserved pairing_antisym_gaussian_sum_identities_2) sp
  have c := Fintype.card_congr ((prod_basis_construction n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (prod_basis_construction n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (prod_basis_construction n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (prod_basis_construction n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (bilinear_form_wrapper n).comp T T = bilinear_form_wrapper n :=
    LinearMap.BilinForm.ext_basis (prod_basis_construction n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.psi_alpha]
      simp [bilinear_form_wrapper, prod_basis_construction, rational_symplectic_form]
    · rw [t1, t2, G.matrix_of_pair_index]
      simp [bilinear_form_wrapper, prod_basis_construction, rational_symplectic_form, Pi.single_apply, eq_comm]
    · rw [t2, t1, pairing_antisym_gaussian_sum_identities_2, G.matrix_of_pair_index]
      simp [bilinear_form_wrapper, prod_basis_construction, rational_symplectic_form, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.psi_beta]
      simp [bilinear_form_wrapper, prod_basis_construction, rational_symplectic_form])
  replace k : ∀ a b, rational_symplectic_form (T a) (T b) = rational_symplectic_form a b :=
    fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => mem_integral_lattice_iff_int_repr.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [prod_basis_repr_elim, Sum.elim_inl, ← (bilinear_form_basis_evaluation a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (bilinear_form_basis_evaluation a i).2] at hz
      exact ⟨-z, by rw [prod_basis_repr_elim, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (prod_basis_construction n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := mem_integral_lattice_iff_int_repr.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev quotient_endomorphism_type (L : intermediate_field_Q_galois_automorphisms_alg_closure) (n : Type) :=
  field_fixing_subgroup L →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)

def nondegenerate_action_condition {L : intermediate_field_Q_galois_automorphisms_alg_closure} (E : ℚ → alg_closure_Q) (θ : rational_pair_type n →
    alg_closure_Q) (Φ : quotient_endomorphism_type L n) : Prop :=
  ∀ τ (a a' : rational_pair_type n), Φ τ a = a' → ∃ c : alg_closure_Q, c ≠ 0 ∧
    (fun b => τ.1 (weil_summand 4 E θ a b)) = c • weil_summand 4 E θ a'

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

variable {K M L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_etale_derivations_galois_spectrum K}
    {e : alg_closure_Q →+* ℂ}
  {ε : ℚ → alg_closure_Q} {g l : ℕ} {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {n ι : Type}
    [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → rational_pair_type n →ₗ[ℚ] rational_pair_type (Fin g)}

theorem torsion_subgroup_finite_bound {N g : ℕ} (valuation_bound_submodule : N ≠ 0) :
    {y : rational_pair_type (Fin g) ⧸ integer_lattice_subgroup (Fin g) | N • y = 0}.Finite ∧
    {y : rational_pair_type (Fin g) ⧸ integer_lattice_subgroup (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : rational_pair_type (Fin g) ⧸ integer_lattice_subgroup (Fin g) | N • y = 0} ⊆
      Set.range fun b : pair_of_fin_functions (Fin g) N =>
        (scale_lattice_point_rat b : rational_pair_type (Fin g) ⧸ integer_lattice_subgroup (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := lattice_decomposition_exists valuation_bound_submodule ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

end

end
