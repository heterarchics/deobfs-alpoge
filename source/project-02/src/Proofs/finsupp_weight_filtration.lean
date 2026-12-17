module
public import Proofs.witt_filtration_graded

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure.finsupp_weight_filtration
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.bounded_pole_structure

section Weight
variable {p : ℕ}

theorem expansion_formula_number_field_approximation_and_witt_vectors {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

theorem finsupp_weight_monotone_in_weight {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [expansion_formula_number_field_approximation_and_witt_vectors, expansion_formula_number_field_approximation_and_witt_vectors]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem slice_weight_le_total_weight {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : weight_exponent p i v ≤ degree_weight_witt_verschiebung_filtration p v := by
  unfold weight_exponent degree_weight_witt_verschiebung_filtration
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

theorem slice_weight_explicit_formula {s m : ℕ} (i : Fin s) (a : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (weight_exponent p i) a = ∑ j : Fin m, a (i, j) * p ^ ((j : ℕ) + 1) := by
  rw [expansion_formula_number_field_approximation_and_witt_vectors, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [weight_exponent, mul_ite]

variable [Fact p.Prime]

theorem coefficient_le_weight {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b := by
  have frame_derivative_formula : 0 < degree_weight_witt_verschiebung_filtration p v := by
    unfold degree_weight_witt_verschiebung_filtration
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [expansion_formula_number_field_approximation_and_witt_vectors]
  calc b v ≤ b v * degree_weight_witt_verschiebung_filtration p v := Nat.le_mul_of_pos_right _ frame_derivative_formula
    _ ≤ ∑ u, b u * degree_weight_witt_verschiebung_filtration p u :=
      Finset.single_le_sum (f := fun u => b u * degree_weight_witt_verschiebung_filtration p u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

theorem bounded_weight_set_finite_partition_series_bounds (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((coefficient_le_weight b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell
variable (p : ℕ) [Fact p.Prime] {s m : ℕ} (l : ℕ)

theorem monotone_in_y_finsupp_weight_filtration {y y' w₀ : ℕ} (h : y ≤ y') {b : Fin s × Fin m →₀ ℕ} (hb : bounded_weight_condition_witt_verschiebung_filtration p l y w₀ b) :
    bounded_weight_condition_witt_verschiebung_filtration p l y' w₀ b := by
  obtain ⟨h1, h2, h3⟩ := hb
  have hT : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
  refine ⟨fun i => (h1 i).trans ?_, h2, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hT
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem holds_at_weight_bound {w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w₀) :
    bounded_weight_condition_witt_verschiebung_filtration p l (w₀ + l) w₀ b := by
  have hT : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  refine ⟨fun i => ?_, hb, ?_⟩
  · have hd : Finsupp.weight (weight_exponent p i) b ≤ w₀ := (finsupp_weight_monotone_in_weight (slice_weight_le_total_weight i) b).trans hb
    have hT' : (1 : ℤ) ≤ (p : ℤ) ^ m := by exact_mod_cast hT
    have hd' : ((Finsupp.weight (weight_exponent p i) b : ℕ) : ℤ) ≤ w₀ := by exact_mod_cast hd
    have hw : (w₀ : ℤ) ≤ w₀ * (p : ℤ) ^ m := le_mul_of_one_le_right (by positivity) hT'
    have moller_character_formula : (0 : ℤ) ≤ ((Finsupp.weight (weight_exponent p i) b : ℕ) : ℤ) := by positivity
    have h_last_bound : (0 : ℤ) ≤ l * (p : ℤ) ^ m := by positivity
    rw [abs_le]
    push_cast
    constructor <;> nlinarith
  · calc w₀ ≤ (w₀ + l) * p ^ m := (Nat.le_add_right w₀ l).trans (Nat.le_mul_of_pos_right _ hT)
      _ ≤ _ := Nat.le_add_left _ _

theorem threshold_exists {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w₀)
    (hc : ¬ bounded_weight_condition_witt_verschiebung_filtration p l c w₀ b) :
    ∃ y, c < y ∧ y ≤ w₀ + l ∧ bounded_weight_condition_witt_verschiebung_filtration p l y w₀ b ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l (y - 1) w₀ b := by
  classical
  have hex : ∃ y, bounded_weight_condition_witt_verschiebung_filtration p l y w₀ b := ⟨_, holds_at_weight_bound p l hb⟩
  have hpos : c < Nat.find hex := by
    by_contra h
    exact hc (monotone_in_y_finsupp_weight_filtration p l (not_lt.1 h) (Nat.find_spec hex))
  exact ⟨Nat.find hex, hpos, Nat.find_min' hex (holds_at_weight_bound p l hb), Nat.find_spec hex,
    Nat.find_min hex (by omega)⟩

theorem implies_weight_bound {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : bounded_weight_condition_witt_verschiebung_filtration p l c w₀ b) :
    w₀ ≤ (m * s * (l + c) + c) * p ^ m := by
  obtain ⟨h1, -, h3⟩ := hb
  have total_coeff_degree : ∀ i, Finsupp.weight (weight_exponent p i) b ≤ (l + c) * p ^ m := fun i => by
    have h := (abs_le.1 (h1 i)).2
    have : ((Finsupp.weight (weight_exponent p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have existence_special_eigenvector : ∀ v : Fin s × Fin m, degree_weight_witt_verschiebung_filtration p v ≤ m * ∑ i, weight_exponent p i v := fun v => by
    have hs : ∑ i, weight_exponent p i v = p ^ ((v.2 : ℕ) + 1) := by simp [weight_exponent]
    rw [hs]
    unfold degree_weight_witt_verschiebung_filtration
    exact Nat.mul_le_mul_right _ v.2.isLt
  have heq : Finsupp.weight (fun v => m * ∑ i, weight_exponent p i v) b = m * ∑ i, Finsupp.weight (weight_exponent p i) b := by
    simp only [expansion_formula_number_field_approximation_and_witt_vectors, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring
  have hwt : Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ m * ∑ i, Finsupp.weight (weight_exponent p i) b := (finsupp_weight_monotone_in_weight existence_special_eigenvector b).trans heq.le
  have hsum : ∑ i, Finsupp.weight (weight_exponent p i) b ≤ s * ((l + c) * p ^ m) :=
    (Finset.sum_le_sum fun i _ => total_coeff_degree i).trans (by simp)
  calc w₀ ≤ Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b + c * p ^ m := h3
    _ ≤ m * (s * ((l + c) * p ^ m)) + c * p ^ m :=
      Nat.add_le_add_right (hwt.trans (Nat.mul_le_mul_left _ hsum)) _
    _ = _ := by ring

end Shell

section Degree
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H)

theorem alg_valuation_pow {x : R} (hx : x ∈ Φ.F 1) (k : ℕ) : x ^ k ∈ Φ.F k := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih => rw [pow_succ]; exact Φ.mul ih hx

theorem product_in_filtration_finsupp_weight_filtration {ι : Type} (t : Finset ι) (y : ι → R) (e : ι → ℕ) (h : ∀ i ∈ t, y i ∈ Φ.F (e i)) :
    ∏ i ∈ t, y i ∈ Φ.F (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem algebra_map_in_zero_filtration_finsupp_weight_filtration (a : K) : algebraMap K R a ∈ Φ.F 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a Φ.one

theorem eval_monomial_in_filtration_finsupp_weight_filtration {S σ ι : Type} [CommSemiring S] [Fintype σ] (c : S →+* R)
    (hc : ∀ z, c z ∈ Φ.F 0) (x : σ → R) (hx : ∀ i, x i ∈ Φ.F 1) (t : Finset ι) (a : ι → σ →₀ ℕ) (r : ι → S)
    {d : ℕ} (hd : ∀ j ∈ t, ∑ i, a j i ≤ d) : eval₂ c x (∑ j ∈ t, monomial (a j) (r j)) ∈ Φ.F d := by
  rw [eval₂_sum]
  refine Submodule.sum_mem _ fun j hj => Φ.mono (hd j hj) ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simpa using Φ.mul (hc (r j)) (product_in_filtration_finsupp_weight_filtration Φ _ _ _ fun i _ => alg_valuation_pow Φ (hx i) (a j i))

end Degree

section Edge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
  {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H)

theorem pderiv_in_filtration {g : ℕ} {y : R} {ξ : Fin s → R} (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (o : Option (Fin s)) :
    eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) := by
  have hP : pderiv o E.P = ∑ a ∈ E.P.support, monomial (a - Finsupp.single o 1) (E.P.coeff a * (a o : _)) := by
    conv_lhs => rw [E.P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => pderiv_monomial
  rw [eval_constant_coeff, hP]
  refine eval_monomial_in_filtration_finsupp_weight_filtration Φ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K)))
    (fun z => ?_) (fun o : Option (Fin s) => o.elim y ξ) (fun o => ?_) E.P.support
    (fun a => a - Finsupp.single o 1) (fun a => E.P.coeff a * (a o : WittVector p K)) fun a ha => ?_
  · rw [RingHom.comp_apply]
    exact algebra_map_in_zero_filtration_finsupp_weight_filtration Φ _
  · cases o with
    | none => exact E.mem.1
    | some i => exact E.mem.2.1 i
  · have h1 := le_totalDegree ha
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h1
    have h2 := E.deg
    calc ∑ i, (a - Finsupp.single o 1 : Option (Fin s) →₀ ℕ) i ≤ ∑ i, a i :=
          Finset.sum_le_sum fun i _ => by simp only [Finsupp.coe_tsub, Pi.sub_apply]; exact Nat.sub_le _ _
      _ ≤ g - 1 := by omega

theorem mem_F_of_M {g : ℕ} {y : R} {ξ : Fin s → R} (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (hg : 0 < g) : E.M ∈ Φ.F g := by
  refine Submodule.neg_mem _ ?_
  have h := Φ.mul E.mem.2.2.1 (pderiv_in_filtration Φ E (some E.i₀))
  rwa [show 1 + (g - 1) = g by omega] at h

theorem mem_F_of_M_prime {g : ℕ} {y : R} {ξ : Fin s → R} (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (hg : 0 < g) : E.M' ∈ Φ.F g := by
  refine Submodule.neg_mem _ ?_
  have h := Φ.mul E.mem.2.2.2 (pderiv_in_filtration Φ E none)
  rwa [show 1 + (g - 1) = g by omega] at h

theorem M_mul_M_prime_eq_one {g : ℕ} {y : R} {ξ : Fin s → R} (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) : E.M * E.M' = 1 := by
  have key : ∀ u u' a b : R, u * b = 1 → u' * a = 1 → -(u * a) * -(u' * b) = 1 :=
    fun u u' a b hb ha => by linear_combination (u' * a) * hb + ha
  exact key _ _ _ _ E.hu E.hu'

end Edge

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
  {s H g m : ℕ} {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {B : Type} [DecidableEq B] (𝒯 : tree_data_witt_verschiebung_filtration_2 p K Φ g B)
  (η : B → Fin m → mv_poly_ring_witt_verschiebung_filtration R s m) (N : ℕ)

theorem rank_zero_iff_root {β : B} : 𝒯.rk β = 0 ↔ β = 𝒯.root :=
  ⟨fun h => by
    by_contra kernel_nonzero
    have := (𝒯.step β kernel_nonzero).1
    omega, fun h => h ▸ 𝒯.adjoin_single_finite_dim_le_degree⟩

theorem iterate_at_root_is_identity (Q₀ : mv_poly_ring_witt_verschiebung_filtration R s m) (n : ℕ) : tree_recursive_polynomial p K 𝒯 η N Q₀ n 𝒯.root = Q₀ := by
  cases n <;> simp [tree_recursive_polynomial]

theorem iterate_succ_nonroot (Q₀ : mv_poly_ring_witt_verschiebung_filtration R s m) (n : ℕ) {β : B} (h : β ≠ 𝒯.root) :
    tree_recursive_polynomial p K 𝒯 η N Q₀ (n + 1) β =
      up_succ_decomposition_operator_norm_indicator_properties (𝒯.pos β) (η β) (𝒯.E β h).M' N (tree_recursive_polynomial p K 𝒯 η N Q₀ n (𝒯.par β)) := by
  simp only [tree_recursive_polynomial, dif_neg h]

theorem iterate_is_linear_map (n : ℕ) (β : B) :
    ∃ L : mv_poly_ring_witt_verschiebung_filtration R s m →ₗ[R] mv_poly_ring_witt_verschiebung_filtration R s m, ∀ Q₀, tree_recursive_polynomial p K 𝒯 η N Q₀ n β = L Q₀ := by
  induction n generalizing β with
  | zero => exact ⟨LinearMap.id, fun Q₀ => by simp [tree_recursive_polynomial]⟩
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · exact ⟨LinearMap.id, fun Q₀ => by rw [h, iterate_at_root_is_identity]; rfl⟩
    · obtain ⟨L, hL⟩ := ih (𝒯.par β)
      refine ⟨LinearMap.mulLeft R (C ((𝒯.E β h).M' ^ N)) ∘ₗ
        (aeval fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v).toLinearMap ∘ₗ L,
        fun Q₀ => ?_⟩
      rw [iterate_succ_nonroot 𝒯 η N Q₀ n h, hL]
      rfl

theorem iterate_stabilizes_below_rank (Q₀ : mv_poly_ring_witt_verschiebung_filtration R s m) (n : ℕ) :
    ∀ β : B, 𝒯.rk β ≤ n → tree_recursive_polynomial p K 𝒯 η N Q₀ (n + 1) β = tree_recursive_polynomial p K 𝒯 η N Q₀ n β := by
  induction n with
  | zero =>
    intro β hβ
    rw [(rank_zero_iff_root 𝒯 (β := β)).1 (by omega), iterate_at_root_is_identity, iterate_at_root_is_identity]
  | succ n ih =>
    intro β hβ
    by_cases h : β = 𝒯.root
    · rw [h, iterate_at_root_is_identity, iterate_at_root_is_identity]
    · have h1 := (𝒯.step β h).1
      rw [iterate_succ_nonroot 𝒯 η N Q₀ _ h, iterate_succ_nonroot 𝒯 η N Q₀ _ h, ih _ (by omega)]

theorem iterate_depends_only_on_rank (Q₀ : mv_poly_ring_witt_verschiebung_filtration R s m) {n : ℕ} {β : B} (hn : 𝒯.rk β ≤ n) :
    tree_recursive_polynomial p K 𝒯 η N Q₀ n β = tree_recursive_polynomial p K 𝒯 η N Q₀ (𝒯.rk β) β := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, iterate_stabilizes_below_rank 𝒯 η N Q₀ _ β (by omega), ih (by omega)]

theorem iterate_at_rank_recursive (Q₀ : mv_poly_ring_witt_verschiebung_filtration R s m) {β : B} (h : β ≠ 𝒯.root) :
    tree_recursive_polynomial p K 𝒯 η N Q₀ (𝒯.rk β) β = up_succ_decomposition_operator_norm_indicator_properties (𝒯.pos β) (η β) (𝒯.E β h).M' N
      (tree_recursive_polynomial p K 𝒯 η N Q₀ (𝒯.rk (𝒯.par β)) (𝒯.par β)) := by
  have h1 := (𝒯.step β h).1
  obtain ⟨r, hr⟩ : ∃ r, 𝒯.rk β = r + 1 := ⟨𝒯.rk β - 1, by omega⟩
  rw [hr, iterate_succ_nonroot 𝒯 η N Q₀ r h, iterate_depends_only_on_rank 𝒯 η N Q₀ (by omega)]

end Frames

section variable_index_type_hahn_series_coefficients_and_embeddings
variable {s m : ℕ}

def finsupp_extend_with_extra_coord (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) : tree_node_tree_pullback_submodule (fun _ : Fin s => m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v =>
    if h : v.1.2 = 0 then k v.1.1 else a (v.1.1, ⟨v.1.2 - 1, by have := v.2; simp only at this; omega⟩)

theorem extend_at_zero_coord (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) (i : Fin s) :
    finsupp_extend_with_extra_coord a k ⟨(i, 0), Nat.succ_pos m⟩ = k i := by
  simp [finsupp_extend_with_extra_coord]

theorem extend_at_succ_coord (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) (i : Fin s) (j : Fin m) :
    finsupp_extend_with_extra_coord a k ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩ = a (i, j) := by
  simp [finsupp_extend_with_extra_coord]

theorem extend_injective_finsupp_weight_filtration :
    Function.Injective fun x : (Fin s × Fin m →₀ ℕ) × (Fin s → ℕ) => finsupp_extend_with_extra_coord x.1 x.2 := by
  rintro ⟨a, k⟩ ⟨a', k'⟩ h
  simp only at h
  have hk : k = k' := funext fun i => by
    have := DFunLike.congr_fun h ⟨(i, 0), Nat.succ_pos m⟩
    rwa [extend_at_zero_coord, extend_at_zero_coord] at this
  have ha : a = a' := Finsupp.ext fun v => by
    have := DFunLike.congr_fun h ⟨(v.1, (v.2 : ℕ) + 1), Nat.succ_lt_succ v.2.isLt⟩
    rwa [extend_at_succ_coord, extend_at_succ_coord] at this
  rw [hk, ha]

def equiv_fin_prod_succ (s m : ℕ) : Fin s × Fin (m + 1) ≃ tree_node_tree_pullback_submodule (fun _ : Fin s => m + 1) where
  toFun x := ⟨(x.1, x.2), x.2.isLt⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem prod_over_sigma_rearranged {M : Type} [CommMonoid M] (φ : tree_node_tree_pullback_submodule (fun _ : Fin s => m + 1) → M) :
    ∏ v, φ v = ∏ i : Fin s, (φ ⟨(i, 0), Nat.succ_pos m⟩ *
      ∏ j : Fin m, φ ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩) := by
  rw [← (equiv_fin_prod_succ s m).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_succ]
  rfl

theorem fin_sum_decomposition_succ {M : Type} [AddCommMonoid M] (φ : tree_node_tree_pullback_submodule (fun _ : Fin s => m + 1) → M) :
    ∑ v, φ v = ∑ i : Fin s, (φ ⟨(i, 0), Nat.succ_pos m⟩ +
      ∑ j : Fin m, φ ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩) := by
  rw [← (equiv_fin_prod_succ s m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  rfl

theorem weighted_finsupp_bound (p : ℕ) [Fact p.Prime] (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) {d : ℕ}
    (hk : ∀ i, k i ≤ p ^ m) (ha : ∀ i, Finsupp.weight (weight_exponent p i) a ≤ d * p ^ m) :
    degree_2 p (1 : Fin s → ℝ) (finsupp_extend_with_extra_coord a k) ≤ ((s * (d + 1) : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : degree_2 p (1 : Fin s → ℝ) (finsupp_extend_with_extra_coord a k) =
      (∑ v, (finsupp_extend_with_extra_coord a k v : ℝ) * (p : ℝ) ^ (v.1.2 + 1)) / (p : ℝ) ^ (m + 1) := by
    rw [degree_2, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [monomial_weight, Pi.one_apply, one_mul, nsmul_eq_mul]
    ring
  have hw : ∀ i, (Finsupp.weight (weight_exponent p i) a : ℝ) = ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1) :=
    fun i => by rw [slice_weight_explicit_formula]; push_cast; rfl
  rw [key, div_le_iff₀ (pow_pos hp _), fin_sum_decomposition_succ]
  simp only [extend_at_zero_coord, extend_at_succ_coord]
  calc ∑ i : Fin s, ((k i : ℝ) * (p : ℝ) ^ (0 + 1) +
        ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1 + 1))
      ≤ ∑ _i : Fin s, ((p : ℝ) ^ m * p + p * (d * (p : ℝ) ^ m)) := by
        refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
        · rw [zero_add, pow_one]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk i) hp.le
        · calc ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1 + 1)
              = p * ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = p * (Finsupp.weight (weight_exponent p i) a : ℝ) := by rw [hw]
            _ ≤ p * (d * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left (by exact_mod_cast ha i) hp.le
    _ = ((s * (d + 1) : ℕ) : ℝ) * (p : ℝ) ^ (m + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

variable (K : Type) [Field K]

def linear_combination_monomial_map_finsupp_weight_filtration (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) :
    (A × (Fin s → Fin (n + 1)) → K) →ₗ[K] computable_with_exp_bound K (fun _ : Fin s => m + 1) :=
  Fintype.linearCombination K fun x => monomial (finsupp_extend_with_extra_coord x.1.1 fun i => (x.2 i : ℕ)) 1

def prod_x_minus_elements {R : Type} [CommRing R] [Algebra K R] (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ)
    (ξ : Fin s → R) : (A × (Fin s → Fin (n + 1)) → K) →ₗ[K] mv_poly_ring_witt_verschiebung_filtration R s m :=
  Fintype.linearCombination K fun x => monomial x.1.1 (∏ i, ξ i ^ (x.2 i : ℕ))

theorem coeff_linear_combination_monomial (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) (u : A × (Fin s → Fin (n + 1)) → K)
    (x : A × (Fin s → Fin (n + 1))) :
    (linear_combination_monomial_map_finsupp_weight_filtration K A n u).coeff (finsupp_extend_with_extra_coord x.1.1 fun i => (x.2 i : ℕ)) = u x := by
  rw [linear_combination_monomial_map_finsupp_weight_filtration, Fintype.linearCombination_apply, coeff_sum]
  simp only [coeff_smul, coeff_monomial]
  rw [Finset.sum_eq_single x (fun y _ hy => by
    rw [if_neg, smul_zero]
    intro h
    have h' := extend_injective_finsupp_weight_filtration (a₁ := (y.1.1, fun i => (y.2 i : ℕ))) (a₂ := (x.1.1, fun i => (x.2 i : ℕ))) h
    simp only [Prod.mk.injEq] at h'
    exact hy (Prod.ext (Subtype.ext h'.1) (funext fun i => Fin.ext (congr_fun h'.2 i))))
    (fun h => absurd (Finset.mem_univ x) h)]
  simp

theorem linear_combination_monomial_nonzero_finsupp_weight_filtration (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) {u : A × (Fin s → Fin (n + 1)) → K}
    (hu : u ≠ 0) : linear_combination_monomial_map_finsupp_weight_filtration K A n u ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hu
  intro h
  apply hx
  rw [← coeff_linear_combination_monomial K A n u x, h, poly_bound_coeff_zero]
  rfl

theorem monomial_combination_in_weighted_ideal (p : ℕ) [Fact p.Prime] {A : Finset (Fin s × Fin m →₀ ℕ)} {d : ℕ}
    (hA : ∀ a ∈ A, ∀ i, Finsupp.weight (weight_exponent p i) a ≤ d * p ^ m) (u : A × (Fin s → Fin (p ^ m + 1)) → K) :
    linear_combination_monomial_map_finsupp_weight_filtration K A (p ^ m) u ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => m + 1) K 1 ((s * (d + 1) : ℕ) : ℝ) := by
  rw [linear_combination_monomial_map_finsupp_weight_filtration, Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  rw [Set.mem_setOf_eq, Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))]
  exact weighted_finsupp_bound p _ _ (fun i => Nat.lt_succ_iff.1 (x.2 i).isLt) (hA _ x.1.2)

theorem ev_eval2_commute (p : ℕ) [Fact p.Prime] {R A : Type} [CommRing R] [Algebra K R] [CommRing A]
    [Algebra K A] (B : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) (ξ : Fin s → R) (f : R →ₐ[K] A)
    (x : Fin s → WittVector p A) (hx : ∀ i, (x i).coeff 0 = f (ξ i)) (u : B × (Fin s → Fin (n + 1)) → K) :
    entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev K (fun _ : Fin s => m + 1) x (linear_combination_monomial_map_finsupp_weight_filtration K B n u) =
      eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (prod_x_minus_elements K B n ξ u) := by
  rw [linear_combination_monomial_map_finsupp_weight_filtration, prod_x_minus_elements, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum,
    eval₂_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, smul_monomial, eval₂_monomial, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    prod_over_sigma_rearranged, Fintype.prod_prod_type, Finset.prod_mul_distrib]
  simp only [extend_at_zero_coord, extend_at_succ_coord, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_prod, map_pow,
    ← hx, smul_mul_assoc]

theorem coeff_in_filtered_subring {R : Type} [CommRing R] [Algebra K R] {H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H)
    (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) {ξ : Fin s → R} (hξ : ∀ i, ξ i ∈ Φ.F 1)
    (u : A × (Fin s → Fin (n + 1)) → K) (b : Fin s × Fin m →₀ ℕ) :
    (prod_x_minus_elements K A n ξ u).coeff b ∈ Φ.F (s * n) ∧ (b ∉ A → (prod_x_minus_elements K A n ξ u).coeff b = 0) := by
  rw [prod_x_minus_elements, Fintype.linearCombination_apply, coeff_sum]
  simp only [coeff_smul, coeff_monomial]
  refine ⟨Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_, fun hb => ?_⟩
  · split_ifs
    · refine Φ.mono ?_ (product_in_filtration_finsupp_weight_filtration Φ _ _ _ fun i _ => alg_valuation_pow Φ (hξ i) _)
      calc ∑ i, (x.2 i : ℕ) ≤ ∑ _i : Fin s, n := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (x.2 i).isLt
        _ = s * n := by simp
    · exact zero_mem _
  · refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg (fun h : (x.1 : Fin s × Fin m →₀ ℕ) = b => hb (h ▸ x.1.2)), smul_zero]

end variable_index_type_hahn_series_coefficients_and_embeddings

section Arithmetic

theorem nat_inequality_bound_25gst {s g T r c y : ℕ} (hr : r + 1 ≤ s) (h_smul_eq_2 : c ≤ y) :
    s * T + r * (25 * g * s * c * T) + 25 * g * s * y * T ≤ s * T + 25 * g * s ^ 2 * y * T := by
  have h1 : r * (25 * g * s * c * T) ≤ r * (25 * g * s * y * T) := Nat.mul_le_mul_left _ (by gcongr)
  calc s * T + r * (25 * g * s * c * T) + 25 * g * s * y * T
      ≤ s * T + (r + 1) * (25 * g * s * y * T) := by nlinarith
    _ ≤ s * T + s * (25 * g * s * y * T) := by gcongr
    _ = s * T + 25 * g * s ^ 2 * y * T := by ring

theorem nat_inequality_bound_52gsyt {s g T y : ℕ} (hs : 0 < s) (hg : 0 < g) (hT : 0 < T) (hy : 0 < y) :
    s * T + 25 * g * s ^ 2 * y * T + 1 ≤ 52 * g * s ^ 2 * y * T := by
  have hP : 1 ≤ g * s * y := Nat.mul_pos (Nat.mul_pos hg hs) hy
  have hQ : 1 ≤ s * T := Nat.mul_pos hs hT
  have e : g * s ^ 2 * y * T = (g * s * y) * (s * T) := by ring
  have h : 1 * (s * T) ≤ (g * s * y) * (s * T) := Nat.mul_le_mul_right _ hP
  have h' : 1 * 1 ≤ (g * s * y) * (s * T) := Nat.mul_le_mul hP hQ
  rw [show 52 * g * s ^ 2 * y * T = 52 * (g * s ^ 2 * y * T) by ring,
    show 25 * g * s ^ 2 * y * T = 25 * (g * s ^ 2 * y * T) by ring, e]
  omega

theorem nat_inequality_bound_27gscT {s g T r c : ℕ} (hr : r ≤ s) (hs : 0 < s) (hg : 0 < g) (hc : 0 < c) :
    s * T + r * (25 * g * s * c * T) + s * c * T ≤ 27 * g * s ^ 2 * c * T := by
  have h1 : s * T ≤ s * c * T := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hc)
  have h2 : r * (25 * g * s * c * T) ≤ s * (25 * g * s * c * T) := Nat.mul_le_mul_right _ hr
  have h3 : s * c * T ≤ g * s ^ 2 * c * T := by
    have : s ≤ g * s ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  nlinarith

end Arithmetic

end bounded_height_framework.height_bound_implications.bounded_pole_structure.finsupp_weight_filtration
