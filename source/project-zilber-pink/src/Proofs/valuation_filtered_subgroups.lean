import Proofs.spectral_approximation_predicate

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_and_integral_closure.X
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv toroidal_decomposition_data map_int_to_rat le_pow_base_bound)

open MulAction in
theorem hensel_lemma_holds {G : Type} [Group G] {Γ P A : Subgroup G} {𝓗 : Set G} {p : ℕ} (hp : p.Prime)
    (h : ∀ β ∈ 𝓗, (∀ γ ∈ Γ, γ * β ∈ 𝓗) ∧ ∃ γ ∈ Γ, β⁻¹ * γ * β ∉ P) {S : Finset G} (cS : S.card ≤ p + 1)
    (hS : ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ P) (d : ∀ N : Subgroup G, (N.subgroupOf Γ).Normal →
      (∀ γ ∈ Γ, γ ∈ N ↔ ∀ β ∈ 𝓗, β⁻¹ * γ * β ∈ P) → p ∣ N.relIndex Γ) (n : (A.subgroupOf Γ).Normal) (nd : ¬ p ∣ A.relIndex Γ) :
    ∀ β ∈ 𝓗, ∀ β' ∈ 𝓗, ∃ γ ∈ A, β⁻¹ * γ * β' ∈ P := fun β m β' m' => by
  classical
  let Ω : SubMulAction Γ (G ⧸ P) := ⟨QuotientGroup.mk '' 𝓗, by rintro γ _ ⟨β, b, rfl⟩; exact ⟨_, (h β b).1 γ γ.2, rfl⟩⟩
  have q : ∀ (γ : Γ) (β β' : G), γ • (β' : G ⧸ P) = β ↔ β⁻¹ * γ * β' ∈ P := fun γ β β' => by
    rw [eq_comm, mul_assoc]; exact QuotientGroup.eq
  have sub : (Ω : Set (G ⧸ P)) ⊆ (S.image (QuotientGroup.mk : G → G ⧸ P) : Finset _) := by
    rintro _ ⟨β, b, rfl⟩
    obtain ⟨t, ht, e⟩ := hS β b
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, ht, QuotientGroup.eq.2 e⟩)
  have : Fintype Ω := ((Finset.finite_toSet _).subset sub).fintype
  have c' : Fintype.card Ω ≤ p + 1 := (Nat.card_eq_fintype_card (α := Ω)).symm.trans_le
    ((Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans cS))
  have k : ((toPermHom Γ Ω).ker.map Γ.subtype).subgroupOf Γ = _ := Subgroup.comap_map_eq_self_of_injective Γ.subtype_injective _
  have d := d ((toPermHom Γ Ω).ker.map Γ.subtype) (by rw [k]; infer_instance) fun γ g => by
    refine (SetLike.ext_iff.1 k ⟨γ, g⟩).trans ⟨fun a β m => (q ⟨γ, g⟩ β β).1
      (congrArg Subtype.val (DFunLike.congr_fun (show toPermHom Γ Ω ⟨γ, g⟩ = 1 from a) (⟨_, β, m, rfl⟩ : Ω))), fun a => Equiv.ext ?_⟩
    rintro ⟨_, β, m, rfl⟩
    exact Subtype.ext ((q ⟨γ, g⟩ _ _).2 (a β m))
  have := Fact.mk hp
  rw [Subgroup.relIndex, k, Subgroup.index_ker] at d
  obtain ⟨⟨_, γ, rfl⟩, o⟩ := exists_prime_orderOf_dvd_card' p d
  rw [← Subgroup.orderOf_coe] at o
  set N := A.subgroupOf Γ
  have exponent_q_P := N.pow_index_mem γ
  have o' : orderOf (toPermHom Γ Ω (γ ^ N.index)) = p := by
    rw [map_pow, Nat.Coprime.orderOf_pow (by rw [o]; exact (Nat.Prime.coprime_iff_not_dvd hp).2 nd), o]
  generalize γ ^ N.index = g at exponent_q_P o'
  have cayley_transform_cayley_transform_exponential := Equiv.Perm.isCycle_of_prime_order (o' ▸ hp : (orderOf (toPermHom Γ Ω g)).Prime)
    (((Finset.card_le_univ _).trans c').trans_lt (by have := hp.two_le; omega))
  have one : ∀ ω ω' : Ω, g • ω = ω → g • ω' = ω' → ω = ω' := fun ω ω' a a' =>
    Finset.card_le_one.1 (show (toPermHom Γ Ω g).supportᶜ.card ≤ 1 by rw [Finset.card_compl, ← cayley_transform_cayley_transform_exponential.orderOf, o']; omega) ω
      (Finset.mem_compl.2 (Equiv.Perm.notMem_support.2 a)) ω' (Finset.mem_compl.2 (Equiv.Perm.notMem_support.2 a'))
  have mv : ∀ ω : Ω, ∃ a ∈ N, g • a • ω ≠ a • ω := fun ω => by_contra fun ne => by
    simp only [not_exists, not_and, not_not] at ne
    have f : g • ω = ω := by simpa using ne 1 N.one_mem
    obtain ⟨_, b, hb, rfl⟩ := ω
    obtain ⟨c, hc, implies_E⟩ := (h _ hb).2
    have := one _ _ (ne _ (n.conj_mem' g exponent_q_P ⟨c, hc⟩)) f
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
    exact implies_E ((q ⟨c, hc⟩ _ _).1 (congrArg Subtype.val (one _ _ this f)))
  obtain ⟨a, ha, u⟩ := mv ⟨_, β, m, rfl⟩
  obtain ⟨a', ha', u'⟩ := mv ⟨_, β', m', rfl⟩
  obtain ⟨i, e⟩ := cayley_transform_cayley_transform_exponential.exists_pow_eq u' u
  rw [← map_pow] at e
  refine ⟨(a⁻¹ * g ^ i * a').1, N.mul_mem (N.mul_mem (N.inv_mem ha) (N.pow_mem exponent_q_P i)) ha', (q _ _ _).1 ?_⟩
  rw [mul_smul, mul_smul, inv_smul_eq_iff]
  exact congrArg Subtype.val e
theorem property_R_monotone_with_params {G : Type} [Group G] {Γ A : Subgroup G} {p c : ℕ} (hp : p.Prime) (n : (A.subgroupOf Γ).Normal) (f : A.relIndex Γ ≠ 0)
    (h : ∀ γ ∈ Γ, γ ^ c ∈ A) (d : p ∣ A.relIndex Γ) : p ∣ c := by
  have := Fact.mk hp
  have : Finite (Γ ⧸ A.subgroupOf Γ) := Nat.finite_of_card_ne_zero f
  obtain ⟨x, o⟩ := exists_prime_orderOf_dvd_card' (G := Γ ⧸ A.subgroupOf Γ) p d
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
  exact o ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (γ ^ c)).2 (h γ γ.2))

variable {n p : ℕ} {v : transcendental_witness p}
theorem rational_in_valuation_ring (hp : p.Prime) {q : ℚ} (h : (q : ℂ) ∈ v.V) : (q : ℂ) ∈ algebraic_conditions v := by
  have : ¬ (p : ℤ) ∣ q.den := fun ⟨k, e⟩ => (Nat.prime_iff_prime_int.1 hp).not_isUnit (q.isCoprime_num_den.isUnit_of_dvd' (divisibility_coprime_base (v := v) hp (by
    refine Eq.trans_lt (congrArg _ ?_) (submatrix_2 (mul_mem (intCast_mem _ k) h) v.lt)
    rw [← mul_assoc, show (p : ℂ) * k = q.den by exact_mod_cast e.symm]
    exact_mod_cast q.den_mul_eq_num.symm)) ⟨k, e⟩)
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem _ _) (unit_valuation_element_has_inverse_in_subring hp (natCast_mem _ _) (by exact_mod_cast not_dvd_implies_valuation_eq_one hp this))
theorem coprime_inverse_in_valuation_ring (hp : p.Prime) {d : ℕ} (c : d.Coprime p) : (d : ℂ) ≠ 0 ∧ (d : ℂ)⁻¹ ∈ v.V := by
  have : v.V.valuation d = 1 := by
    exact_mod_cast not_dvd_implies_valuation_eq_one (v := v) hp (mt Int.natCast_dvd_natCast.1 (hp.coprime_iff_not_dvd.1 c.symm))
  exact ⟨fun e => by simp [e] at this, mem_of_valuation_le_one_2 (by simp [this])⟩
theorem bilinear_rank (hp : p.Prime) (v : transcendental_witness p) {x : ℂ} (h : x ∈ algebraic_closure_Q_in_C) : ∃ j : ℕ, p ^ j * x ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)).exists_integral_multiple
  obtain ⟨j, a, n, rfl⟩ := WfDvdMonoid.max_power_factor d0 (Nat.prime_iff_prime_int.1 hp).irreducible
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := v.V))
  have := r_le_f_r (show algebraMap v.V ℂ y ∈ v.V from y.2)
  rw [e, zsmul_eq_mul, Int.cast_mul, mul_right_comm, map_mul, not_dvd_implies_valuation_eq_one hp n, mul_one] at this
  exact ⟨j, mem_of_valuation_le_one_2 (by exact_mod_cast this)⟩
theorem weight_ker_subgroup (hp : p.Prime) {x α β : ℂ} {i j : ℤ} (h : x ∈ algebraic_closure_Q_in_C) (a : v.V.valuation α = v.V.valuation p ^ i)
    (b : v.V.valuation β = v.V.valuation p ^ j) (l : i < j) (e : ∀ m : ℕ, ∃ z ∈ v.V, α ^ m * x = z * β ^ m) : x = 0 := by_contra fun n => by
  obtain ⟨k, u⟩ := bilinear_rank hp v (algebraic_closure_Q_in_C.inv_mem h)
  obtain ⟨z, w, e⟩ := e (k + 1)
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have p0 : v.V.valuation p ≠ 0 := by simp [p1]
  have α0 : α ≠ 0 := by rintro rfl; exact zpow_ne_zero i p0 (a.symm.trans (map_zero _))
  have y : β / (α * p) ∈ v.V := mem_of_valuation_le_one_2 (by
    rw [map_div₀, map_mul, a, b, ← zpow_add_one₀ p0, ← zpow_sub₀ p0]; exact zpow_le_one₀ (zero_lt_iff.2 p0) v.lt.le (by omega))
  refine (submatrix_2 (mul_mem (mul_mem w (pow_mem y (k + 1))) u) v.lt).ne (Eq.trans (congrArg _ ?_) (map_one _))
  rw [div_pow, ← mul_div_assoc, ← e, mul_pow]; field_simp; ring

section
variable {G : Type} [Group G] (ν : G →* sq_matrix n ℂ) (S : Subring ℂ)
def K : Subgroup G where
  carrier := {g | matrix_entries_in_subring_factorization_bound_matrix_iterates S (ν g) ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates S (ν g⁻¹)}
  one_mem' := by simp only [Set.mem_ofPred_eq, inv_one, map_one, and_self]; exact matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2
  mul_mem' a b := ⟨by rw [map_mul]; exact a.1.mul b.1, by rw [_root_.mul_inv_rev, map_mul]; exact b.2.mul a.2⟩
  inv_mem' a := ⟨a.2, by rw [inv_inv]; exact a.1⟩
def J (c : ℂ) : Subgroup G where
  carrier := {g | g ∈ K ν S ∧ ∃ X, matrix_entries_in_subring_factorization_bound_matrix_iterates S X ∧ ν g = 1 + c • X}
  one_mem' := ⟨one_mem _, 0, fun _ _ => zero_mem _, by simp⟩
  mul_mem' := fun {a b} ⟨k, X, x, e⟩ ⟨k', Y, y, e'⟩ => ⟨mul_mem k k', _, y.add (x.mul k'.1), by
    rw [map_mul, e, add_mul, one_mul, smul_add, smul_mul_assoc, ← add_assoc, ← e']⟩
  inv_mem' := fun {a} ⟨k, X, x, e⟩ => ⟨inv_mem k, _, (k.2.mul x).smul (neg_mem (one_mem _)), by
    have : ν a⁻¹ * (1 + c • X) = 1 := by rw [← e, ← map_mul, inv_mul_cancel, map_one]
    rw [mul_add, mul_one, mul_smul_comm] at this
    rw [neg_one_smul, smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, this]⟩
variable {ν S} {a c : ℂ} {g η : G}
theorem conjugate_j_by_eta_stays_in_j (m : c ∈ S) (x : matrix_entries_in_subring_factorization_bound_matrix_iterates S (a • ν η)) (y : matrix_entries_in_subring_factorization_bound_matrix_iterates S (a • ν η⁻¹)) (h : g ∈ J ν S (a * a * c)) : η * g * η⁻¹ ∈ J ν S c := by
  have k : ∀ g ∈ J ν S (a * a * c), ∃ X, matrix_entries_in_subring_factorization_bound_matrix_iterates S X ∧ ν (η * g * η⁻¹) = 1 + c • X := fun g ⟨_, X, z, e⟩ => ⟨_, (x.mul z).mul y, by
    rw [map_mul, map_mul, e, mul_add, add_mul, mul_one, ← map_mul, mul_inv_cancel, map_one]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c]⟩
  obtain ⟨X, z, e⟩ := k g h
  obtain ⟨Y, z', e'⟩ := k _ (inv_mem h)
  exact ⟨⟨e ▸ matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2.add (z.smul m), by rw [conj_inv, e']; exact matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2.add (z'.smul m)⟩, X, z, e⟩
theorem conjugate_j_by_k_stays_in_j (m : c ∈ S) (k : η ∈ K ν S) (h : g ∈ J ν S c) : η * g * η⁻¹ ∈ J ν S c :=
  conjugate_j_by_eta_stays_in_j m (k.1.smul (one_mem S)) (k.2.smul (one_mem S)) (by rwa [one_mul, one_mul])
theorem j_filtration_decreasing (m : a ∈ S) : J ν S (c * a) ≤ J ν S c := fun _ ⟨k, X, x, e⟩ => ⟨k, _, x.smul m, by rw [e, smul_smul]⟩
theorem p_power_in_j_filtration (m : c ∈ S) (h : g ∈ J ν S (c * p)) : g ^ p ∈ J ν S (c * p * p) := by
  obtain ⟨k, X, x, e⟩ := h
  have : ∀ j : ℕ, ∃ Y, matrix_entries_in_subring_factorization_bound_matrix_iterates S Y ∧ ν (g ^ j) = 1 + (c * p * j) • X + (c * p) ^ 2 • Y := fun j => by
    induction j with
    | zero => exact ⟨0, fun _ _ => zero_mem _, by simp⟩
    | succ j ih =>
      obtain ⟨Y, y, f⟩ := ih
      refine ⟨_, ((x.mul x).smul (natCast_mem S j)).add (y.mul k.1), ?_⟩
      rw [pow_succ, map_mul, f, add_mul, smul_mul_assoc _ Y]; generalize Y * ν g = Z; rw [e]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; push_cast; module
  obtain ⟨Y, y, f⟩ := this p
  exact ⟨pow_mem k p, _, x.add (y.smul m), by rw [f]; module⟩
theorem iterated_p_power_in_j_filtration (h : g ∈ J ν S p) (j : ℕ) : g ^ p ^ j ∈ J ν S (p ^ j) := j_filtration_decreasing (natCast_mem S p) (by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [pow_succ p, pow_mul, pow_succ]; exact p_power_in_j_filtration (pow_mem (natCast_mem S p) j) ih)
theorem torsion_element_power_in_j (hp : p.Prime) (k : g ∈ K ν v.V.toSubring) (r : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (ν g)) : ∃ N, 0 < N ∧ g ^ N ∈ J ν v.V.toSubring p := by
  have := Fact.mk hp
  have s : ∀ m : ℕ, matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (ν (g ^ m)) := fun m => by
    induction m with
    | zero => rw [pow_zero, map_one]; exact matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2
    | succ m ih => rw [pow_succ, map_mul]; exact ih.mul r
  choose z y hy e using fun m i j => show ∃ k : ℤ, ∃ y ∈ v.V, _ = k + p * y from s m i j
  obtain ⟨a, b, l, f⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := fun m i j => (z m i j : ZMod p)) fun _ => Set.mem_univ _
  choose w hw using fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 (congrFun₂ f i j)
  refine ⟨b - a, Nat.sub_pos_of_lt l, pow_mem k _, _, (pow_mem k a).2.mul (N := of fun i j => w i j + y b i j - y a i j)
    fun i j => sub_mem (add_mem (intCast_mem _ _) (hy ..)) (hy ..), ?_⟩
  rw [← mul_smul_comm, show (p : ℂ) • of _ = ν (g ^ b) - ν (g ^ a) from Matrix.ext fun i j => ?_, mul_sub, ← map_mul, ← map_mul,
    inv_mul_cancel, map_one, add_sub_cancel]
  · exact congrArg ν (eq_inv_mul_of_mul_eq (by rw [← pow_add, Nat.add_sub_cancel' l.le]))
  · have : (z b i j : ℂ) - z a i j = p * w i j := by exact_mod_cast hw i j
    rw [Matrix.sub_apply, e, e]
    show (p : ℂ) * (_ - _) = _
    linear_combination -this
end

variable {E E' : sq_matrix n ℂ} (i : E' * E = 1)
include i
theorem definable_x (X : sq_matrix n ℂ) (l : Fin n → ℂ) (x y) : (E' * (E * diagonal l * E' * X) * E) x y = l x * (E' * X * E) x y := by
  rw [← diagonal_mul]; simp only [← mul_assoc, i, one_mul]
theorem construct_H_from_e (X : sq_matrix n ℂ) (l : Fin n → ℂ) (x y) : (E' * (X * (E * diagonal l * E')) * E) x y = (E' * X * E) x y * l y := by
  rw [← mul_diagonal]; simp only [mul_assoc, i, mul_one]
theorem make_tuple (X : sq_matrix n ℂ) : E * (E' * X * E) * E' = X := by
  have := mul_eq_one_comm.1 i
  rw [← mul_assoc, ← mul_assoc, this, one_mul, mul_assoc, this, mul_one]
variable (hp : p.Prime) (a : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring E) (a' : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring E')
include hp a a'
theorem subring_membership_via_valuation {t : sq_matrix n ℚ} {c : ℕ} (o : ∀ x y, x ≠ y → (E' * le_pow_base_bound t * E) x y ∈ v.V)
    (b : ∀ m, matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring ((p : ℂ) ^ c • le_pow_base_bound t ^ m)) : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound t) := by
  have : ∀ k, matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring ((p : ℂ) ^ k • le_pow_base_bound t) → matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound t) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
    refine fun h => ih fun x y => ?_
    set T := (p : ℂ) ^ (k + 1) • le_pow_base_bound t with hT
    have s : ∀ x y, x ≠ y → v.V.valuation ((E' * T * E) x y) < 1 := fun x y n => by
      have := submatrix_2 (mul_mem (pow_mem (natCast_mem v.V p) k) (o x y n)) v.lt
      rwa [hT, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, pow_succ', mul_assoc]
    have d : ∀ m, matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (T ^ m) ∧ ∀ x, v.V.valuation ((E' * T ^ m * E) x x - (E' * T * E) x x ^ m) < 1 := fun m => by
      induction m with
      | zero => exact ⟨by rw [pow_zero]; exact matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2, by simp [i]⟩
      | succ m ih =>
      refine ⟨by rw [pow_succ]; exact ih.1.mul h, fun x => ?_⟩
      rw [show E' * T ^ (m + 1) * E = E' * T * E * (E' * T ^ m * E) by
        rw [mul_assoc _ E, ← mul_assoc E, ← mul_assoc E, mul_eq_one_comm.1 i, one_mul, pow_succ', mul_assoc, mul_assoc, mul_assoc],
        mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), pow_succ', add_sub_right_comm, ← mul_sub, mul_comm]
      exact v.V.valuation.map_add_lt (submatrix_2 ((a'.mul h).mul a x x) (ih.2 x)) (v.V.valuation.map_sum_lt one_ne_zero fun y m =>
        submatrix_2 ((a'.mul ih.1).mul a y x) (s x y (Finset.ne_of_mem_erase m).symm))
    have s' : ∀ x y, v.V.valuation ((E' * T * E) x y) < 1 := fun x y => by_contra fun n => by
      obtain rfl := not_not.1 (mt (s x y) n)
      have := v.V.valuation.map_sub_lt (submatrix_2 ((a'.mul ((b (c + 1)).smul (pow_mem (natCast_mem _ p) (k * (c + 1))))).mul a x x) v.lt) ((d (c + 1)).2 x)
      rw [show T ^ (c + 1) = (p : ℂ) • (p : ℂ) ^ (k * (c + 1)) • (p : ℂ) ^ c • le_pow_base_bound t ^ (c + 1) by
        rw [hT, _root_.smul_pow, smul_smul, smul_smul]; congr 1; ring, mul_smul_comm (p : ℂ), smul_mul_assoc (p : ℂ), Matrix.smul_apply, smul_eq_mul,
        sub_sub_cancel, map_pow] at this
      exact (one_le_pow₀ (not_lt.1 n)).not_gt this
    have e : T x y = ((p ^ (k + 1) * t x y : ℚ) : ℂ) := by simp [hT]
    obtain ⟨z, m, f⟩ := low_valuation_element_divisible_by_p hp (show T x y ∈ algebraic_conditions v from e ▸ rational_in_valuation_ring hp (e ▸ h x y)) (by
      rw [← make_tuple i T, mul_apply]
      exact v.V.valuation.map_sum_lt one_ne_zero fun b _ => submatrix_2 (a' b y) (by
        rw [mul_apply]; exact v.V.valuation.map_sum_lt one_ne_zero fun c _ => mul_comm (E x c) _ ▸ submatrix_2 (a x c) (s' c b)))
    rw [hT, pow_succ', mul_smul, Matrix.smul_apply, smul_eq_mul] at f
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) f ▸ m
  exact this c (by simpa using b 1)
theorem commute_adjoin_element {g : sq_matrix n ℂ} (q : matrix_entries_in_subring_factorization_bound_matrix_iterates algebraic_closure_Q_in_C.toSubalgebra.toSubring (E' * g * E)) {l : Fin n → ℂ} {w : Fin n → ℤ}
    (u : ∀ j, v.V.valuation (l j) = v.V.valuation p ^ w j) (h : ∀ m : ℕ, ∃ Z Z', matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring Z ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring Z' ∧
      ∀ Δ, Δ = E * diagonal (fun j => l j ^ m) * E' → Δ * g = Z * Δ ∧ g * Δ = Δ * Z') :
    Commute (E * diagonal (fun j => (w j : ℂ)) * E') g := by
  refine (make_tuple i _).symm.trans (Eq.trans (congrArg (E * · * E') (Matrix.ext fun x y => ?_)) (make_tuple i _))
  rw [definable_x i, construct_H_from_e i]
  rcases lt_trichotomy (w x) (w y) with s | s | s
  · rw [weight_ker_subgroup hp (q x y) (u x) (u y) s fun m => let ⟨Z, _, z, _, e⟩ := h m; ⟨_, (a'.mul z).mul a x y, by
      rw [← definable_x i _ (fun j => l j ^ m), (e _ rfl).1, construct_H_from_e i]⟩, mul_zero, zero_mul]
  · rw [s, mul_comm]
  · rw [weight_ker_subgroup hp (q x y) (u y) (u x) s fun m => let ⟨_, Z, _, z, e⟩ := h m; ⟨_, (a'.mul z).mul a x y, by
      rw [mul_comm, ← construct_H_from_e i _ (fun j => l j ^ m), (e _ rfl).2, definable_x i, mul_comm]⟩, mul_zero, zero_mul]

end almost_complex_lattice_automorphic.transfer_structure_and_integral_closure.X
