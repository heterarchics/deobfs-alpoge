import Mathlib.NumberTheory.SumFourSquares
import Proofs.bilinear_torsion_representability

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M : intermediate_field_Q_galois_automorphisms_alg_closure} {A B C : proper_integral_group_object_etale_derivations_galois_spectrum K} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g : ℕ} {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev eight_copies (n : Type) : Type := Σ _ : Fin 8, n

def integral_pair_condition (L : AddSubgroup (rational_pair_type n)) (a : rational_pair_type n) : Prop :=
  ∀ b ∈ L, ∃ z : ℤ, rational_symplectic_form a b = z

structure reduction_structure_abelian_variety_period_torsor (L : AddSubgroup (rational_pair_type n))
    (T : rational_pair_type (eight_copies n) ≃ₗ[ℚ] rational_pair_type (eight_copies n)) (l : ℕ) : Prop where
  sp : ∀ a b, rational_symplectic_form (T a) (T b) = rational_symplectic_form a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, sigma_component_linear_map_gaussian_sum_identities i (T a) ∈ L) → a ∈ integer_lattice_subgroup _
  up : ∀ a ∈ integer_lattice_subgroup _, ∀ i, l • sigma_component_linear_map_gaussian_sum_identities i (T a) ∈ L
  keep : ∀ y : rational_pair_type n →ₗ[ℚ] rational_pair_type n, (∀ a ∈ L, y a ∈ L) →
    (∀ a, integral_pair_condition L a → integral_pair_condition L (y a)) →
    ∀ a ∈ integer_lattice_subgroup _, T.symm (block_linear_map_gaussian_sum_identities (fun _ : Fin 8 => y) (T a)) ∈ integer_lattice_subgroup _

def int_subgroup_of_rat : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def dual_lattice (L : AddSubgroup (rational_pair_type n)) : AddSubgroup (rational_pair_type n) where
  carrier := {a | ∀ b ∈ L, bilinear_form_from_pair n a b ∈ int_subgroup_of_rat}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def matrix_linear_map_abelian_variety_period_torsor (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (Fin 4 → rational_pair_type n) →ₗ[ℚ] Fin 4 → rational_pair_type n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def coordinate_pairing_form : (Fin 4 → rational_pair_type n) →ₗ[ℚ] (Fin 4 → rational_pair_type n) →ₗ[ℚ] ℚ :=
  ∑ i, (bilinear_form_from_pair n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
variable {G G' : AddSubgroup (rational_pair_type n)} {u v : Fin 4 → rational_pair_type n}

theorem matrix_linear_map_eval (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → rational_pair_type n) (i) :
    matrix_linear_map_abelian_variety_period_torsor A u i = ∑ j, A i j • u j := by
  simp [matrix_linear_map_abelian_variety_period_torsor]

theorem coordinate_pairing_form_eval (u v : Fin 4 → rational_pair_type n) :
    coordinate_pairing_form u v = ∑ i, bilinear_form_from_pair n (u i) (v i) := by
  simp [coordinate_pairing_form]

theorem coordinate_pairing_form_antisymm (u v : Fin 4 → rational_pair_type n) :
    coordinate_pairing_form u v = -coordinate_pairing_form v u := by
  rw [coordinate_pairing_form_eval, coordinate_pairing_form_eval, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => pairing_antisym_gaussian_sum_identities_2 _ _

theorem coordinate_pairing_form_adjoint (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 →
    rational_pair_type n) :
    coordinate_pairing_form u (matrix_linear_map_abelian_variety_period_torsor A v) = coordinate_pairing_form (matrix_linear_map_abelian_variety_period_torsor Aᵀ u) v := by
  simp only [coordinate_pairing_form_eval, matrix_linear_map_eval, map_sum, map_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem matrix_product_scalar_action {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ}
    (h : A * A' = s • 1)
    (u : Fin 4 → rational_pair_type n) : matrix_linear_map_abelian_variety_period_torsor A (matrix_linear_map_abelian_variety_period_torsor A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [matrix_linear_map_eval, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem matrix_map_preserves_subgroup (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) :
    matrix_linear_map_abelian_variety_period_torsor A u i ∈ G :=
  matrix_linear_map_eval A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem pairing_dual_integral (h : ∀ i, u i ∈ dual_lattice G) (h' : ∀ i, v i ∈ G) :
    coordinate_pairing_form u v ∈ int_subgroup_of_rat :=
  coordinate_pairing_form_eval u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem pairing_integral_dual_integral (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ dual_lattice G) :
    coordinate_pairing_form u v ∈ int_subgroup_of_rat :=
  coordinate_pairing_form_antisymm u v ▸ neg_mem (pairing_dual_integral h' h)

theorem element_of_span_implies_membership (h : ∀ v : Fin 4 → rational_pair_type n, (∀ i, v i ∈ G) →
    coordinate_pairing_form u v ∈ int_subgroup_of_rat) (i) : u i ∈ dual_lattice G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [coordinate_pairing_form_eval, Finset.sum_eq_single i (fun j _ c => by
      rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem scalar_mult_preserves_lattice_membership {m : ℕ} (k : ∀ a ∈ integer_lattice_subgroup n,
    m • a ∈ G) {a : rational_pair_type n} (h : a ∈ dual_lattice G) : m • a ∈ integer_lattice_subgroup n :=
  integral_pairing_membership fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [bilinear_form_eq_underlying_gaussian_sum_identities, map_nsmul]
    exact this

theorem double_span_collapse (h : G ≤ integer_lattice_subgroup n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ integer_lattice_subgroup n, m • a ∈ G) {x : rational_pair_type n}
    (q : x ∈ dual_lattice (dual_lattice G)) : x ∈ G := by
  have c : ∀ y : rational_pair_type n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := lattice_membership_criterion m0 (Q := G.comap (nsmulAddMonoidHom m)) k
    (x := (m : ℚ)⁻¹ • x)
    (by
      rw [c]
      exact integral_pairing_membership fun b p => q b fun a r =>
        pairing_integer_on_lattice p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [bilinear_form_eq_underlying_gaussian_sum_identities, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [bilinear_form_eq_underlying_gaussian_sum_identities, map_smul]
      exact this
  exact c x ▸ this

theorem bilinear_form_equivalence_with_matrix_condition (h : G ≤ integer_lattice_subgroup n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ integer_lattice_subgroup n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → rational_pair_type n) :
    ((∀ i, u i ∈ dual_lattice G) ∧ ∀ i, (v - matrix_linear_map_abelian_variety_period_torsor A u) i ∈ G) ↔ ∀ u' v' : Fin 4 →
      rational_pair_type n,
      (∀ i, u' i ∈ dual_lattice G) → (∀ i, (v' - matrix_linear_map_abelian_variety_period_torsor A u') i ∈ G) →
        coordinate_pairing_form u u' + coordinate_pairing_form v v' ∈ int_subgroup_of_rat := by
  have le : G ≤ dual_lattice G :=
    fun a p b q => pairing_integer_on_lattice (h p) (h q)
  have iso : ∀ u v : Fin 4 → rational_pair_type n, (∀ i, u i ∈ dual_lattice G) →
    (∀ i, (v - matrix_linear_map_abelian_variety_period_torsor A u) i ∈ G) →
      ∀ u' v' : Fin 4 → rational_pair_type n, (∀ i, u' i ∈ dual_lattice G) →
        (∀ i, (v' - matrix_linear_map_abelian_variety_period_torsor A u') i ∈ G) →
        coordinate_pairing_form u u' + coordinate_pairing_form v v' ∈ int_subgroup_of_rat := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = matrix_linear_map_abelian_variety_period_torsor A u + w := ⟨v - matrix_linear_map_abelian_variety_period_torsor A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = matrix_linear_map_abelian_variety_period_torsor A u' + w' := ⟨v' - matrix_linear_map_abelian_variety_period_torsor A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : coordinate_pairing_form (m • u) (m • u') ∈ int_subgroup_of_rat :=
      coordinate_pairing_form_eval (m • u) (m • u') ▸ sum_mem fun i _ =>
        pairing_integer_on_lattice (scalar_mult_preserves_lattice_membership k
          (p i)) (scalar_mult_preserves_lattice_membership k (p' i))
    have b₂ := pairing_dual_integral (matrix_map_preserves_subgroup A p) q'
    have b₃ := pairing_integral_dual_integral q (matrix_map_preserves_subgroup A p')
    have b₄ := pairing_dual_integral (fun i => le (q i)) q'
    have h_b3_prop : coordinate_pairing_form (matrix_linear_map_abelian_variety_period_torsor A u) (matrix_linear_map_abelian_variety_period_torsor A u') = s * coordinate_pairing_form u
      u' := by
      rw [coordinate_pairing_form_adjoint, matrix_product_scalar_action a₂, map_zsmul,
        LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, h_b3_prop]
    simp only [nsmul_eq_mul]
    linear_combination coordinate_pairing_form u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := element_of_span_implies_membership (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (matrix_map_preserves_subgroup A q i)
  have residue_field_eval := element_of_span_implies_membership (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have power_2 : ∀ i, (v - matrix_linear_map_abelian_variety_period_torsor A u) i ∈ dual_lattice G :=
    fun i => sub_mem (residue_field_eval i) (matrix_map_preserves_subgroup A pu i)
  have pt := element_of_span_implies_membership (u := matrix_linear_map_abelian_variety_period_torsor Aᵀ (v - matrix_linear_map_abelian_variety_period_torsor A u))
    (G := dual_lattice G) fun x q => by
    have z : ∀ y : Fin 4 → rational_pair_type n, ∀ i, (matrix_linear_map_abelian_variety_period_torsor A y - matrix_linear_map_abelian_variety_period_torsor A y) i ∈ G :=
      fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub,
      coordinate_pairing_form_adjoint] at this
  have := matrix_map_preserves_subgroup A (fun i => double_span_collapse h m0 k (pt i)) i
  rw [matrix_product_scalar_action a₁] at this
  have := sub_mem (k _ (scalar_mult_preserves_lattice_membership k (power_2 i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e,
    add_sub_cancel_left,
    one_smul] at this

theorem exists_matrix_with_norm_plus_one_equals_m_sq {m : ℕ} (m0 : m ≠ 0) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M : intermediate_field_Q_galois_automorphisms_alg_closure} {A B C : proper_integral_group_object_etale_derivations_galois_spectrum K} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
  {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A}
variable {T : rational_pair_type (eight_copies (Fin g)) ≃ₗ[ℚ] rational_pair_type (eight_copies (Fin g))} {l : ℕ}

theorem reduction_structure_abelian_variety_period_torsor.divisibility_implies_lattice_membership_via_kernel (h : is_good_period_map A X π)
    (z : reduction_structure_abelian_variety_period_torsor π.ker T l) {γ : field_fixing_subgroup K} (f : gamma_torsion_and_fixed_point A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (rational_symplectic_form a b)) = ε (rational_symplectic_form (U a) (U b))) →
      ∀ a, 8 • a ∈ integer_lattice_subgroup _ →
        T.symm (block_linear_map_gaussian_sum_identities (fun _ : Fin 8 => U) (T a)) - a ∈ integer_lattice_subgroup _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.valuation_to_absolute_value_valuation_norm_height_bounds.left_mult_conjugation 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have h_pi_vanish : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (sigma_decomp_injective fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, linear_map_commutes_with_projection_gaussian_sum_identities,
      linear_map_commutes_with_projection_gaussian_sum_identities, map_nsmul T,
      map_nsmul (sigma_component_linear_map_gaussian_sum_identities i), hy]
  · obtain ⟨x, rfl⟩ := exists_scalar_multiple_decomposition (m := 8) (by decide) x
    exact hy x ▸ h_pi_vanish x q
  obtain ⟨x, rfl⟩ := exists_scalar_multiple_decomposition (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (integral_pairing_membership fun w p => by
      simpa only [bilinear_form_eq_underlying_gaussian_sum_identities, map_nsmul, LinearMap.smul_apply,
        smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := exists_scalar_multiple_decomposition c0 b
  have exponential_size_bound : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.surjective_cover _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, exponential_size_bound⟩)
  rw [← hs, ← map_nsmul] at exponential_size_bound
  have period_matrix_col0 : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl exponential_size_bound)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, frame_derivative_formula⟩ := exists_scalar_multiple_decomposition (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := bilinear_form_on_integer_set_is_integer (k₁ (u1 x1)) (k₁ period_matrix_col0)
  obtain ⟨z₂, e₂⟩ := bilinear_form_on_integer_set_is_integer (k₁ x1) (k₁ period_matrix_col0)
  obtain ⟨z₃, e₃⟩ := q _ (h_pi_vanish v (frame_derivative_formula ▸ exponential_size_bound))
  obtain ⟨h_sl2_point, e₄⟩ := q _ exponential_size_bound
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 exponential_size_bound)
  have e₆ : rational_symplectic_form x (c • s) = h_sl2_point * (1 / 8) := by
    rw [← e₄, bilinear_form_eq_underlying_gaussian_sum_identities (8 • x), map_nsmul (bilinear_form_from_pair _), LinearMap.smul_apply,
      nsmul_eq_mul, bilinear_form_eq_underlying_gaussian_sum_identities]
    ring
  rw [e₆, (exponential_multiplicative_integer_power t _ _).1, map_zpow₀, f.2, ← (exponential_multiplicative_integer_power t _ _).1,
    ← e₆] at e₅
  have e₇ : ε (rational_symplectic_form (U x) (U (c • s)) - rational_symplectic_form x (c • s)) = 1 :=
    mul_right_cancel₀ (exponential_multiplicative_integer_power t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨h_evaluation, e₈⟩ := (double_rational_integer_iff _).1 ((X.half_dim_intersection.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have h_arith := congrArg (fun w => rational_symplectic_form x (U w - w)) frame_derivative_formula
  refine ⟨z₁ - z₂ - z₃ + h_evaluation, ?_⟩
  simp only [hy]
  simp only [bilinear_form_eq_underlying_gaussian_sum_identities, map_sub, map_nsmul, LinearMap.sub_apply,
    LinearMap.smul_apply] at e₁ e₂ e₃ e₈ h_arith ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ h_arith ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - h_arith

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end
