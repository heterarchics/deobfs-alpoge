import Proofs.matrix_weight_support
import Proofs.unipotent_weight_pairing
import Proofs.iwasawa_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.is_pull_family
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition
open frobenius_lift_framework (graded_structure)
open differential_order (graded_hopf_algebra_structure)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
def monotone_predicate_le (g : Matrix a b F) : Prop := ∀ i j, g i j ∈ O
def respects_quadratic_scaling (E E' : Matrix (Fin n) b F) : Prop := ∃ k k' : sq_matrix n F, monotone_predicate_le O k ∧ monotone_predicate_le O k' ∧ k' * k = 1 ∧ E' = k * E
variable {O} {E E' E'' : Matrix (Fin n) b F}
theorem monotone_predicate_le.mul [Fintype b] {g : Matrix a b F} {h : Matrix b c F} (u : monotone_predicate_le O g) (v : monotone_predicate_le O h) : monotone_predicate_le O (g * h) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (u i k) (v k j)
theorem monotone_predicate_le.add {g h : Matrix a b F} (u : monotone_predicate_le O g) (v : monotone_predicate_le O h) : monotone_predicate_le O (g + h) := fun i j => add_mem (u i j) (v i j)
theorem monotone_predicate_le.sub_2 {g h : Matrix a b F} (u : monotone_predicate_le O g) (v : monotone_predicate_le O h) : monotone_predicate_le O (g - h) := fun i j => sub_mem (u i j) (v i j)
theorem monotone_predicate_le.smul {g : Matrix a b F} (u : monotone_predicate_le O g) {x : F} (h : x ∈ O) : monotone_predicate_le O (x • g) := fun i j => mul_mem h (u i j)
theorem diagonal_matrix_entries_in_subring {d : Fin n → F} (h : ∀ i, d i ∈ O) : monotone_predicate_le O (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, zero_mem _]
theorem is_rational_identity : monotone_predicate_le O (1 : sq_matrix n F) := diagonal_matrix_entries_in_subring fun _ => one_mem _
theorem respects_quadratic_scaling.identity_2 : respects_quadratic_scaling O E E := ⟨1, 1, is_rational_identity, is_rational_identity, one_mul _, (Matrix.one_mul _).symm⟩
theorem respects_quadratic_scaling.symm : respects_quadratic_scaling O E E' → respects_quadratic_scaling O E' E := fun ⟨k, k', u, v, e, r⟩ =>
  ⟨k', k, v, u, mul_eq_one_comm.1 e, by rw [r, ← Matrix.mul_assoc, e, Matrix.one_mul]⟩
theorem respects_quadratic_scaling.trans : respects_quadratic_scaling O E E' → respects_quadratic_scaling O E' E'' → respects_quadratic_scaling O E E'' := fun ⟨k, k', u, v, e, r⟩ ⟨h, h', u', v', e', r'⟩ =>
  ⟨h * k, k' * h', u'.mul u, v.mul v', by rw [mul_assoc, ← mul_assoc h', e', one_mul, e], by rw [r', r, Matrix.mul_assoc]⟩
theorem respects_quadratic_scaling.mul [Fintype b] (h : respects_quadratic_scaling O E E') (g : Matrix b c F) : respects_quadratic_scaling O (E * g) (E' * g) :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_assoc]⟩
theorem respects_quadratic_scaling.smul (h : respects_quadratic_scaling O E E') (x : F) : respects_quadratic_scaling O (x • E) (x • E') :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_smul]⟩
theorem respects_quadratic_scaling.lift_factorization_existence {x : F} (z : x ≠ 0) (h : respects_quadratic_scaling O (x • E) (x • E')) : respects_quadratic_scaling O E E' := by
  simpa only [inv_smul_smul₀ z] using h.smul x⁻¹
theorem unit_map_preserves_matrix_equiv {W : Type} [CommRing W] {f : W →+* F} (h : ∀ w, f w ∈ O) {k : sq_matrix n W} (u : IsUnit k) : respects_quadratic_scaling O E (k.map f * E) :=
  let ⟨k', e⟩ := u.exists_left_inv
  ⟨k.map f, k'.map f, fun _ _ => h _, fun _ _ => h _, by rw [← Matrix.map_mul, e]; exact map_one f.mapMatrix, rfl⟩

variable {A A' g g' : sq_matrix n F}
theorem proj (e : A' * A = 1) {x : Fin n → F} (hx : ∀ i, x i ∈ O) (S : Fin n → Prop) [DecidablePred S]
    (h : ∀ i j, S i → ¬ S j → ∃ c ∈ O, c * (x j - x i) = 1) (u : monotone_predicate_le O (A * diagonal x * A')) :
    monotone_predicate_le O (A * diagonal (fun i => if S i then 1 else 0) * A') := by
  have k : ∀ c ∈ O, monotone_predicate_le O (A * diagonal (fun _ => c) * A') := fun c m => by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_eq_one_comm.1 e]; exact is_rational_identity.smul m
  let C : Subsemiring (Fin n → F) :=
    { carrier := {d | monotone_predicate_le O (A * diagonal d * A')}
      mul_mem' := fun u v => by
        have := monotone_predicate_le.mul u v
        rwa [mul_assoc, ← mul_assoc A', ← mul_assoc A', e, one_mul, ← mul_assoc, mul_assoc A, diagonal_mul_diagonal] at this
      one_mem' := k 1 (one_mem _)
      add_mem' := fun u v => by have := monotone_predicate_le.add u v; rwa [← add_mul, ← mul_add, diagonal_add] at this
      zero_mem' := k 0 (zero_mem _) }
  let y : Fin n → C := fun i => ⟨x, u⟩ + ⟨_, k _ (neg_mem (hx i))⟩
  obtain ⟨r, s, t⟩ : IsCoprime (∏ i with S i, y i) (∏ j with ¬ S j, y j) :=
    .prod_left fun i hi => .prod_right fun j hj => by
      obtain ⟨c, m, q⟩ := h i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      exact ⟨⟨_, k c m⟩, ⟨_, k _ (neg_mem m)⟩, Subtype.ext (funext fun z => by
        show c * (x z + -x i) + -c * (x z + -x j) = 1
        linear_combination q)⟩
  have z : ∀ (T : Finset _) i, i ∈ T → (∏ j ∈ T, y j).1 i = 0 := fun T i m => by
    rw [SubmonoidClass.coe_finset_prod, Finset.prod_apply]
    exact Finset.prod_eq_zero m (add_neg_cancel _)
  have w : (fun i => if S i then 1 else 0) = (s * ∏ j with ¬ S j, y j).1 := funext fun i => by
    have q : r.1 i * (∏ i with S i, y i).1 i + s.1 i * (∏ j with ¬ S j, y j).1 i = 1 := congrFun (congrArg Subtype.val t) i
    show _ = s.1 i * (∏ j with ¬ S j, y j).1 i
    split_ifs with d
    · rwa [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero, zero_add, eq_comm] at q
    · rw [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero]
  exact w ▸ (s * ∏ j with ¬ S j, y j).2

variable {H : graded_structure n l} {μ : Fin l → ℤ}
variable (H μ F) in
def good_pair_structure_good_pair_approximation (w : ℤ) : sq_matrix n F := diagonal fun i => if H.wt i ⬝ᵥ μ = w then 1 else 0
theorem inverse_integrality (γ : hypothesis_structure_nonzero_weights H O.toSubring) (h : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (u : monotone_predicate_le O g) : monotone_predicate_le O g' := by
  obtain ⟨κ, k⟩ := ((isUnit_iff_isUnit_det _).2 γ.transpose_relation).exists_left_inv
  have k' : κ.map O.toSubring.subtype * transpose_relation H.L F = 1 := by
    rw [← filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition.ring_hom_map_identity_matrix O.toSubring.subtype, ← Matrix.map_mul, k]; exact map_one O.toSubring.subtype.mapMatrix
  rw [← one_mul g', ← k', ← h.transpose_relation e, mul_assoc, mul_assoc, e, mul_one]
  exact monotone_predicate_le.mul (fun i j => (κ i j).2) (monotone_predicate_le.mul (fun i j => u j i) fun i j => intCast_mem O _)
theorem diag_weight_shift (γ : graded_hopf_algebra_structure H O.toSubring) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : parabolic_automorphism_structure H.L A) (e : A * A' = 1) (hk : g' ∈ G H ⊤ ⊤) (ia : monotone_predicate_le O g)
    (e1 : A = g * g') (h1 : monotone_predicate_le O (A * good_pair_structure_good_pair_approximation F H μ 1 * A')) (h2 : monotone_predicate_le O (A * good_pair_structure_good_pair_approximation F H (-μ) 1 * A')) :
    ∃ m m', parabolic_automorphism_structure H.L m' ∧ m' * m = 1 ∧ m' ∈ approx_condition_A H F (weight_ker_subgroup ⊤ μ) ∧ monotone_predicate_le O (A * m) ∧ monotone_predicate_le O (m' * A') := by
  have δ := (γ.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights
  have hP : ∀ j, monotone_predicate_le O (A * good_pair_structure_good_pair_approximation F H μ (H.wt j ⬝ᵥ μ) * A') := fun j => by
    have := abs_le.1 (w j)
    obtain q | q | q : H.wt j ⬝ᵥ μ = 1 ∨ H.wt j ⬝ᵥ μ = -1 ∨ H.wt j ⬝ᵥ μ = 0 := by omega
    · rwa [q]
    · simpa only [q, good_pair_structure_good_pair_approximation, dotProduct_neg, neg_eq_iff_eq_neg] using h2
    · have := (is_rational_identity.sub_2 h1).sub_2 h2
      rw [← e, ← sub_mul, ← sub_mul, ← mul_one_sub, ← mul_sub, good_pair_structure_good_pair_approximation, good_pair_structure_good_pair_approximation, ← diagonal_one, diagonal_sub, diagonal_sub] at this
      convert this using 3
      refine congrArg diagonal (funext fun i => ?_)
      have := abs_le.1 (w i)
      rw [q, dotProduct_neg]
      split_ifs <;> first | omega | simp
  obtain ⟨ρ, height_zero_real, r1, -⟩ := γ.constant_direction_field.refine μ
  obtain ⟨k', hk', ceil_t_pow, -⟩ := δ.G_has_inverses hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := γ.Iwasawa_decomposition (μ := ρ) (fun i a _ => height_zero_real i a) hk'
  have z : ∀ v ∈ weight_ker_subgroup ⊤ μ, v ∈ (⊤ : lie_algebra_basis_structure l) ∧ v ⬝ᵥ μ = 0 := fun v => differential_order.membership_characterization_root_group_frobenius.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.reverse_factorization_in_submonoid z (mul_mem (δ.weight_bound_under_orthogonality z (fun v a b => differential_order.membership_characterization_root_group_frobenius.2 ⟨a, b⟩) r1 hu) (δ.group_embeds_in_submonoid z (torus_in_group_G ht)))
  obtain ⟨k₁, hk₁, matrix_right_inverse, -⟩ := δ.G_has_inverses hk₀
  obtain ⟨m', hm', m1, double_poly_map⟩ := δ.G_has_inverses hm
  have b : monotone_predicate_le O (A * (m * N)) := by
    rw [← e2, e1, mul_assoc, ← mul_one (u * t), ← matrix_right_inverse, ← mul_assoc (u * t), ← mul_assoc g', ceil_t_pow, one_mul]
    exact ia.mul (G_entries_in_A γ.two hk₁)
  have c1 : ∀ s, good_pair_structure_good_pair_approximation F H μ s * m = m * good_pair_structure_good_pair_approximation F H μ s := fun s => Matrix.ext fun i j => by
    rw [good_pair_structure_good_pair_approximation, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt i - H.wt j ∈ weight_ker_subgroup ⊤ μ
    · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (z _ c).2)]
    · rw [differential_order.G_subset hm i j c, zero_mul, zero_mul]
  have i_two_ge_one : monotone_predicate_le O (A * m) := fun i j => by
    have := (hP j).mul b i j
    rw [mul_assoc, ← mul_assoc A', mul_eq_one_comm.1 e, one_mul, mul_assoc, ← mul_assoc _ m, c1, mul_assoc, ← mul_assoc,
      Matrix.mul_apply] at this
    rw [← mul_one (A * m), Matrix.mul_apply]
    convert this using 3 with s
    rw [good_pair_structure_good_pair_approximation, diagonal_mul]
    split_ifs with c
    · rw [one_mul, eq_comm, ← sub_eq_zero]
      exact (δ.up_positive_definite_criterion.1 hN).2 s j fun q => by have := q.2; rw [sub_dotProduct, c] at this; omega
    · rw [zero_mul]
      exact one_apply_ne fun q => c (q ▸ rfl)
  exact ⟨m, m', (δ.group_G_le_weight_submonoid hm').1, double_poly_map, differential_order.G_subset hm', i_two_ge_one, inverse_integrality γ.tohypothesis_structure_nonzero_weights (h.mul (δ.group_G_le_weight_submonoid hm).1) (differential_order.product_of_inverses e m1) i_two_ge_one⟩
def main_integrality_statement : Prop := filtration_structure_module_map_teichmuller_2.uniform_predicate_for_all_primes fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → hypothesis_structure_nonzero_weights H O.toSubring ∧ ∀ A A' : sq_matrix n F, parabolic_automorphism_structure H.L A → A * A' = 1 →
    monotone_predicate_le O (A * good_pair_structure_good_pair_approximation F H μ 1 * A') → monotone_predicate_le O (A * good_pair_structure_good_pair_approximation F H (-μ) 1 * A') →
    ∃ m m', parabolic_automorphism_structure H.L m' ∧ m' * m = 1 ∧ m' ∈ approx_condition_A H F (weight_ker_subgroup ⊤ μ) ∧ monotone_predicate_le O (A * m) ∧ monotone_predicate_le O (m' * A')
theorem rho_commutes_with_smul : main_integrality_statement := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := eventual_algebraicity_holds n l H σ
  obtain ⟨c', h'⟩ := differential_order.graded_hopp_exists_for_large_factorial σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := differential_order.unit_has_inverse_in_subring (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.tohypothesis_structure_nonzero_weights, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact diag_weight_shift γ w a e (K_equals_G_when_two_is_unit (γ.map O.toSubring.subtype).two ▸ hk) (monotone_predicate_le.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
theorem integrality_preserved_under_injective_map {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (proper_subgroup_existence : Function.Injective f) {M : sq_matrix n R}
    (h : parabolic_automorphism_structure H.L (f.mapMatrix M)) : parabolic_automorphism_structure H.L M :=
  of_commute_condition fun i => sub_eq_zero.1 (Matrix.map_injective proper_subgroup_existence (show f.mapMatrix _ = f.mapMatrix _ by rw [ring_hom_commutes_commutator, h, sub_self, map_zero]))

end almost_complex_lattice_automorphic.pade_approximation_main.is_pull_family
