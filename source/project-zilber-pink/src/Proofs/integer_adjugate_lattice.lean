import Proofs.p_adic_approximation
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_good_function
open Matrix Filter
open L (parabolic_automorphism_structure span_rational_characterization lie_algebra_galois_descent ad_linear_map_simultaneous_diagonalization_lie)
open lie_adjugation_intertwining (structure_lt_m scalar_congruence_on_submodule)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
section
variable {n : ℕ} {L : structure_alt_jac n} {K K' : Type} [Field K] [Field K'] {g : GL (Fin n) K}
def evaluate_over_D {ι : Type} (R : Type) [CommRing R] (a : ι → ℤ) : ι → R := fun i => a i
theorem den {ι : Type} [Fintype ι] (x : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ a : ι → ℤ, ∀ i, (a i : ℚ) = d * x i := by
  refine ⟨∏ i, (x i).den, Finset.prod_pos fun i _ => (x i).pos, ?_⟩
  have : ∀ i, ∃ a : ℤ, (a : ℚ) = (∏ i, (x i).den : ℕ) * x i := fun i => by
    obtain ⟨k, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    exact ⟨k * (x i).num, by rw [e]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  choose a h using this
  exact ⟨a, h⟩
theorem span_rational_lattice_le_submodule [CharZero K] {U : nat_le_mul_class n} {P : Submodule K (vec_2 n K)} (h : ∀ a, cast_vec_int_to_rat a ∈ U → evaluate_over_D K a ∈ P) :
    Submodule.span K ((fun x i => (x i : K)) '' (U : Set (vec_2 n ℚ))) ≤ P := Submodule.span_le.2 (by
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨d, d0, a, e⟩ := den x
  have e1 : cast_vec_int_to_rat a = (d : ℚ) • x := funext e
  have e2 : evaluate_over_D K a = (d : K) • fun i => (x i : K) := funext fun i => by
    have := congrArg (Rat.cast : ℚ → K) (e i)
    simpa [evaluate_over_D] using this
  exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 (e2 ▸ h a (e1 ▸ U.smul_mem _ m)))
theorem linear_map_eq_on_integer_vectors [CharZero K] {M : Type} [AddCommGroup M] [Module K M] (f f' : vec_2 n K →ₗ[K] M) (h : ∀ a, f (evaluate_over_D K a) = f' (evaluate_over_D K a)) (x) :
    f x = f' x := span_rational_lattice_le_submodule (U := ⊤) (P := f.eqLocus f') (fun a _ => h a) (span_rational_characterization.2 fun _ => trivial)
theorem map_ad_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : vec_2 n R) : ad L S (f ∘ x) = (ad L R x).map f := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem ad_of_int_cast_via_int_adjugate (R : Type) [CommRing R] (a : vec_2 n ℤ) : ad L R (evaluate_over_D R a) = matrix_int_cast R (ad L ℤ a) := map_ad_map (Int.castRingHom R) a
theorem rank_mul {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    matrix_int_cast R (A * B) = matrix_int_cast R A * matrix_int_cast R B := Matrix.map_mul (f := Int.castRingHom R)
theorem matrix_rank_map_invariant {a b : Type} (κ : K →+* K') (A : Matrix a b ℤ) : (matrix_int_cast K A).map κ = matrix_int_cast K' A := Matrix.ext fun _ _ => map_intCast κ _
theorem ad_mat_mul_int_vec_commutes_ring_hom {a b : Type} [Fintype b] (κ : K →+* K') (A : Matrix a b K) (x : b → ℤ) : A.map κ *ᵥ evaluate_over_D K' x = κ ∘ (A *ᵥ evaluate_over_D K x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum, evaluate_over_D]
theorem ad_gauge_transform_ring_hom {a b : Type} [Fintype a] [Fintype b] (κ : K →+* K') {g' : Matrix a a K} {g : Matrix b b K} {A B : Matrix a b ℤ} {x}
    (e : (g' * matrix_int_cast K A) *ᵥ evaluate_over_D K x = (matrix_int_cast K B * g) *ᵥ evaluate_over_D K x) : g'.map κ *ᵥ matrix_int_cast K' A *ᵥ evaluate_over_D K' x = matrix_int_cast K' B *ᵥ g.map κ *ᵥ evaluate_over_D K' x := by
  rw [mulVec_mulVec, mulVec_mulVec, ← matrix_rank_map_invariant κ A, ← matrix_rank_map_invariant κ B, ← Matrix.map_mul, ← Matrix.map_mul, ad_mat_mul_int_vec_commutes_ring_hom, ad_mat_mul_int_vec_commutes_ring_hom, e]
theorem of_commute_condition [CharZero K] {A : sq_matrix n K} (h : ∀ a, A * ad L K (evaluate_over_D K a) = ad L K (A *ᵥ evaluate_over_D K a) * A) : parabolic_automorphism_structure L A :=
  linear_map_eq_on_integer_vectors (LinearMap.mulLeft K A ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L K) (LinearMap.mulRight K A ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L K ∘ₗ A.mulVecLin) h
theorem centralizer_element_in_central_subalgebra [CharZero K] {A : sq_matrix n K} (h : ∀ a, A * matrix_int_cast K (ad L ℤ a) = matrix_int_cast K (ad L ℤ a) * A) : A ∈ exists_commute L K :=
  linear_map_eq_on_integer_vectors (LinearMap.mulLeft K A ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L K) (LinearMap.mulRight K A ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L K) fun a => by
    have := h a
    rwa [← ad_of_int_cast_via_int_adjugate] at this
theorem central_subalgebra_induction [CharZero K] {P : Submodule K (sq_matrix n K)} (h : ∀ z : sq_matrix n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → matrix_int_cast K z ∈ P) :
    ∀ z ∈ exists_commute L K, z ∈ P := fun z m => by
  classical
  have k : ∀ φ : K →ₗ[ℚ] ℚ, (z.map fun t => (φ t : K)) ∈ P := fun φ => by
    obtain ⟨d, d0, w, e⟩ := den fun p : Fin n × Fin n => φ (z p.1 p.2)
    have s : ∀ (x : K) (m : ℤ), φ (m * x) = m * φ x := fun x m => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := h (of fun i j => w (i, j)) fun a => Matrix.ext fun i j => by
      have := congrArg (fun t => (d : ℚ) * φ t) (congrFun₂ (m (evaluate_over_D K a)) i j)
      simp only [ad_of_int_cast_via_int_adjugate, Matrix.mul_apply, map_sum, matrix_int_cast, Matrix.map_apply, mul_comm (z i _), s, Finset.mul_sum] at this
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mul_apply, of_apply, Int.cast_sum, Int.cast_mul, e]
      convert this using 2 <;> ring
    rw [show matrix_int_cast K (of fun i j => w (i, j)) = (d : K) • z.map fun t => (φ t : K) from Matrix.ext fun i j => by
      simpa [matrix_int_cast] using congrArg (Rat.cast : ℚ → K) (e (i, j))] at this
    exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 this
  have b := Module.Basis.ofVectorSpace ℚ K
  have e : z = ∑ k ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support,
      b k • z.map fun t => (b.coord k t : K) := Matrix.ext fun i j =>
    (b.linearCombination_repr (z i j)).symm.trans ((Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support) (Finset.mem_univ (i, j))) _ fun _ _ => by simp).trans
        (by simp [Matrix.sum_apply, Rat.smul_def, mul_comm]))
  rw [e]
  exact sum_mem fun i _ => P.smul_mem _ (k _)
theorem central_subalgebra_commutes [CharZero K] {A : sq_matrix n K} (h : ∀ z : sq_matrix n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → matrix_int_cast K z * A = A * matrix_int_cast K z) :
    ∀ z ∈ exists_commute L K, z * A = A * z := central_subalgebra_induction (P := (LinearMap.mulRight K A).eqLocus (LinearMap.mulLeft K A)) h
theorem mem_center_iff_commutes {S : Set (sq_matrix n K)} : g ∈ monotone_sub S ↔ ∀ z ∈ S, z * g.1 = g.1 * z :=
  ⟨fun h => h.1, fun h => ⟨h, fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem stabilizer_membership {x : vec_2 n K} : g ∈ of_lb_and x ↔ g.1 *ᵥ x = x :=
  ⟨fun h => h.1, fun h => ⟨h, show g⁻¹.1 *ᵥ x = x by conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem group_G_membership : g ∈ G L K ↔ parabolic_automorphism_structure L g.1 ∧ ∀ z ∈ exists_commute L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, h.1.action_preserves_membership g.mul_inv⟩, mem_center_iff_commutes.2 h.2⟩⟩
theorem G_map_ring_hom [CharZero K] [CharZero K'] (κ : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map κ g ∈ G L K' := by
  refine group_G_membership.2 ⟨of_commute_condition (A := g.1.map κ) fun a => ?_, central_subalgebra_commutes (A := g.1.map κ) fun z m => ?_⟩
  · rw [ad_mat_mul_int_vec_commutes_ring_hom, map_ad_map, ad_of_int_cast_via_int_adjugate, ← matrix_rank_map_invariant κ, ← Matrix.map_mul, ← Matrix.map_mul, ← ad_of_int_cast_via_int_adjugate, (group_G_membership.1 h).1]
  · rw [← matrix_rank_map_invariant κ, ← Matrix.map_mul, ← Matrix.map_mul, (group_G_membership.1 h).2 _ (centralizer_element_in_central_subalgebra fun a => by rw [← rank_mul, ← rank_mul, m])]
theorem valuation_one_sub_one {v : Val K} {A : sq_matrix n K} (h : lifting_condition_integrality_embedding_bounded v 1 A) : lifting_condition_integrality_embedding_bounded v 1 (A - 1) := by
  rw [sub_eq_add_neg]
  exact h.add fun i j => (v.ν.map_neg _).trans_le (identity_matrix_degree_zero i j)
end

section
variable {l : ℕ} [Fact l.Prime] {x y : ℚ_[l]} {u w : ℕ → ℤ} {a b c : Type}
theorem Q_to_B {N : ℕ} {z : ℤ} (h : (N : ℤ) ∣ z) : ‖(z : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ k))
theorem property_R_monotone {ε : ℝ} (h : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ‖(N : ℚ_[l])‖ < ε := by
  obtain ⟨k, e⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := l))
  exact ⟨l ^ k, pow_pos (Fact.out : l.Prime).pos k, by rwa [Nat.cast_pow, norm_pow]⟩
theorem norm_add_le_of_norm_le {r : ℝ} {z : ℚ_[l]} (h : ‖x‖ ≤ r) (h' : ‖y‖ ≤ r) (e : z = x + y) : ‖z‖ ≤ r :=
  e ▸ (IsUltrametricDist.norm_add_le_max x y).trans (max_le h h')
def cauchy_approximation (x : ℚ_[l]) (u : ℕ → ℤ) : Prop := ∀ N : ℕ, 0 < N → ‖x - u N‖ ≤ ‖(N : ℚ_[l])‖
theorem cauchy_approximation.congr_pred (h : cauchy_approximation x u) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : cauchy_approximation x w := fun N p =>
  norm_add_le_of_norm_le (h N p) (Q_to_B (e N p)) (by push_cast; ring)
theorem cauchy_approximation.eq (h : cauchy_approximation x u) (h' : cauchy_approximation y w) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : x = y := by
  by_contra d
  obtain ⟨N, p, q⟩ := property_R_monotone (l := l) (norm_pos_iff.2 (sub_ne_zero.2 d))
  exact q.not_ge (norm_add_le_of_norm_le (h.congr_pred e N p) ((norm_neg _).trans_le (h' N p)) (by ring))
theorem cauchy_approximation.one_2 (h : cauchy_approximation x u) : ‖x‖ ≤ 1 :=
  norm_add_le_of_norm_le ((h 1 one_pos).trans (by simp)) (IsUltrametricDist.norm_intCast_le_one _ (u 1)) (by ring)
theorem int_cauchy_approximation (z : ℤ) : cauchy_approximation (z : ℚ_[l]) fun _ => z := fun N _ => by simp
theorem cauchy_approximation.mul (h : cauchy_approximation x u) (h' : cauchy_approximation y w) : cauchy_approximation (x * y) fun N => u N * w N := fun N p =>
  norm_add_le_of_norm_le (x := x * (y - (w N : ℚ_[l]))) (y := (x - (u N : ℚ_[l])) * (w N : ℚ_[l]))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) h.one_2).trans (h' N p)))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h N p)))
    (by push_cast; ring)
theorem cauchy_approximation.height_sum_le_bounded_arithmetic_instances_3 [Fintype a] {x : a → ℚ_[l]} {u : a → ℕ → ℤ} (h : ∀ i, cauchy_approximation (x i) (u i)) : cauchy_approximation (∑ i, x i) fun N => ∑ i, u i N := fun N p => by
  rw [Int.cast_sum, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => h i N p
theorem approx_exists_adjugate_approximation_lattice (h : ∀ N : ℕ, 0 < N → ∀ N' : ℕ, N' ∣ N → (N' : ℤ) ∣ u N' - u N) : ∃ x : ℚ_[l], cauchy_approximation x u := by
  have k : ∀ N : ℕ, 0 < N → ∀ k ≥ N, ‖(u k.factorial : ℚ_[l]) - u N‖ ≤ ‖(N : ℚ_[l])‖ := fun N p k q => by
    rw [norm_sub_rev, ← Int.cast_sub]
    exact Q_to_B (h _ k.factorial_pos N (Nat.dvd_factorial p q))
  obtain ⟨x, t⟩ := cauchySeq_tendsto_of_complete (u := fun k : ℕ => (u k.factorial : ℚ_[l])) (Metric.cauchySeq_iff.2 fun ε e => by
    obtain ⟨N, p, q⟩ := property_R_monotone (l := l) e
    refine ⟨N, fun i hi j hj => lt_of_le_of_lt ?_ q⟩
    rw [dist_eq_norm]
    exact norm_add_le_of_norm_le (k N p i hi) ((norm_neg _).trans_le (k N p j hj)) (by ring))
  exact ⟨x, fun N p => le_of_tendsto (t.sub_const _).norm (eventually_atTop.2 ⟨N, k N p⟩)⟩
def approx_vec (x : a → ℚ_[l]) (u : ℕ → a → ℤ) : Prop := ∀ i, cauchy_approximation (x i) fun N => u N i
def matrix_entrywise_analytic_analytic_matrix_implicit_function (A : Matrix a b ℚ_[l]) (u : ℕ → Matrix a b ℤ) : Prop := ∀ i j, cauchy_approximation (A i j) fun N => u N i j
theorem approx_matrix_int_cast (A : Matrix a b ℤ) : matrix_entrywise_analytic_analytic_matrix_implicit_function (matrix_int_cast ℚ_[l] A) fun _ => A := fun _ _ => int_cauchy_approximation _
variable {A A' : Matrix a b ℚ_[l]} {s s' : ℕ → Matrix a b ℤ}
theorem matrix_entrywise_analytic_analytic_matrix_implicit_function.eq (h : matrix_entrywise_analytic_analytic_matrix_implicit_function A s) (h' : matrix_entrywise_analytic_analytic_matrix_implicit_function A' s') (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (s N - s' N) i j) : A = A' :=
  Matrix.ext fun i j => (h i j).eq (h' i j) fun N p => e N p i j
theorem matrix_entrywise_analytic_analytic_matrix_implicit_function.mul [Fintype b] {B : Matrix b c ℚ_[l]} {t} (h : matrix_entrywise_analytic_analytic_matrix_implicit_function A s) (h' : matrix_entrywise_analytic_analytic_matrix_implicit_function B t) : matrix_entrywise_analytic_analytic_matrix_implicit_function (A * B) fun N => s N * t N :=
  fun i j => cauchy_approximation.height_sum_le_bounded_arithmetic_instances_3 fun k => (h i k).mul (h' k j)
theorem matrix_entrywise_analytic_analytic_matrix_implicit_function.fin_enum_to_poly_ring [Fintype b] (h : matrix_entrywise_analytic_analytic_matrix_implicit_function A s) (z : b → ℤ) : approx_vec (A *ᵥ evaluate_over_D _ z) fun N => s N *ᵥ z :=
  fun i => cauchy_approximation.height_sum_le_bounded_arithmetic_instances_3 fun k => (h i k).mul (int_cauchy_approximation (z k))
theorem approx_vec.ad {n : ℕ} (L : structure_alt_jac n) {x : vec_2 n ℚ_[l]} {u} (h : approx_vec x u) : matrix_entrywise_analytic_analytic_matrix_implicit_function (ad L _ x) fun N => ad L ℤ (u N) := fun i j => by
  simp only [almost_complex_lattice_automorphic.ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_id]
  exact cauchy_approximation.height_sum_le_bounded_arithmetic_instances_3 fun k => (h k).mul (int_cauchy_approximation _)
end

variable {D D' : data_bundle_almost_complex_lattice_automorphic} {Γ : Type} [Group Γ] {ρ : Γ → ℕ → sq_matrix D.n ℤ} {ρ' : Γ → ℕ → sq_matrix D'.n ℤ} {l : ℕ} [Fact l.Prime]
  {ϱ : Γ →* degree_bound_transfer D.n l} {bound_3 : Γ →* degree_bound_transfer D'.n l}
theorem ex (l : ℕ) [Fact l.Prime] (h : structure_lt_m D ρ) : ∃ ϱ : Γ →* degree_bound_transfer D.n l, alternating_bilinear_trace_nondegenerate ρ ϱ := by
  have : ∀ g i j, ∃ x : ℚ_[l], cauchy_approximation x fun N => ρ g N i j := fun g i j => approx_exists_adjugate_approximation_lattice fun N p N' q => ((h g).2 N p).2.1 N' q i j
  choose m₀ hm₀ using this
  obtain ⟨m, hm⟩ : ∃ m : Γ → sq_matrix D.n ℚ_[l], ∀ g, matrix_entrywise_analytic_analytic_matrix_implicit_function (m g) (ρ g) := ⟨m₀, hm₀⟩
  have o : matrix_int_cast ℚ_[l] (1 : sq_matrix D.n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  let f : Γ →* sq_matrix D.n ℚ_[l] := ⟨⟨m, ((hm 1).eq (approx_matrix_int_cast 1) fun N p => ((h 1).2 N p).1).trans o⟩,
    fun g g' => (hm _).eq ((hm g).mul (hm g')) fun N p => ((h g).2 N p).2.2.1 g'⟩
  have k : ∀ g, lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 (m g) ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) |‖(3 : ℚ_[l])‖| (m g - 1) := fun g => ⟨fun i j => (hm g i j).one_2, fun i j => by
    rw [abs_norm, ← o]
    exact (norm_add_le_of_norm_le (hm g i j 3 three_pos) (Q_to_B ((h g).1 i j)) (by
      simp only [matrix_int_cast, Matrix.sub_apply, Matrix.map_apply, Int.cast_sub]; ring)).trans_eq (by simp)⟩
  refine ⟨f.toHomUnits, fun g => ⟨⟨group_G_membership.2 ⟨of_commute_condition (A := m g) fun a => ?_, central_subalgebra_commutes (A := m g) fun z q => ?_⟩, k g, k g⁻¹⟩,
    fun N p i j => hm g i j N p⟩⟩
  · rw [ad_of_int_cast_via_int_adjugate]
    exact ((hm g).mul (approx_matrix_int_cast _)).eq ((((hm g).fin_enum_to_poly_ring a).ad D.L).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.1 a
  · exact (((hm g).mul (approx_matrix_int_cast z)).eq ((approx_matrix_int_cast z).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.2 z fun a _ =>
      ⟨trivial, fun b _ => by rw [mulVec_mulVec, q, mulVec_mulVec]⟩).symm
variable (h : alternating_bilinear_trace_nondegenerate ρ ϱ) (v : transcendental_witness l) (g : Γ) {U : nat_le_mul_class D.n}
include h
theorem abs_bound : matrix_entrywise_analytic_analytic_matrix_implicit_function (ϱ g).1 (ρ g) := fun i j N p => (h g).2 N p i j
theorem int : lifting_condition_integrality_embedding_bounded v.toVal 1 (rho_commutes_with_smul v (ϱ g)).1 := fun i j => (v.nm _).trans_le (abs_bound h g i j).one_2
theorem proj_second_component : rho_commutes_with_smul v (ϱ g) ∈ bounded_kernel_set D.L v.toVal 1 := by
  have k : ∀ g, lifting_condition_integrality_embedding_bounded v.toVal 1 (rho_commutes_with_smul v (ϱ g)).1 ∧ lifting_condition_integrality_embedding_bounded v.toVal |1| ((rho_commutes_with_smul v (ϱ g)).1 - 1) := fun g =>
    ⟨int h v g, by rw [abs_one]; exact valuation_one_sub_one (int h v g)⟩
  have := k g⁻¹
  rw [map_inv, map_inv] at this
  exact ⟨G_map_ring_hom v.κ (h g).1.1, k g, this⟩
theorem span_implies (f : scalar_congruence_on_submodule U (ρ g)) : ∀ a ∈ cons_bit U, (rho_commutes_with_smul v (ϱ g)).1 *ᵥ a = a :=
  span_rational_lattice_le_submodule (K := ℂ) (P := (rho_commutes_with_smul v (ϱ g)).1.mulVecLin.eqLocus LinearMap.id) fun a m => (ad_mat_mul_int_vec_commutes_ring_hom v.κ (ϱ g).1 a).trans (funext fun i =>
    (congrArg v.κ (((abs_bound h g).fin_enum_to_poly_ring a i).eq (int_cauchy_approximation (a i)) fun N p => f N p a m i)).trans (map_intCast _ _))
theorem eval_shift_hom (f : perm_agreeing_below (ρ g) U U) : ∀ a ∈ cons_bit U, (rho_commutes_with_smul v (ϱ g)).1 *ᵥ a ∈ cons_bit U :=
  span_rational_lattice_le_submodule (K := ℂ) (P := (cons_bit U).comap (rho_commutes_with_smul v (ϱ g)).1.mulVecLin) fun a m => by
    have k : (ϱ g).1 *ᵥ evaluate_over_D _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (vec_2 D.n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := property_R_monotone (l := l) e
      obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨cast_vec_int_to_rat b, bound_iterated, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact norm_add_le_of_norm_le ((abs_bound h g).fin_enum_to_poly_ring a i N p) (Q_to_B (k_leq_R_bound i)) (by simp [cast_vec_int_to_rat])
    show (ϱ g).1.map v.κ *ᵥ evaluate_over_D ℂ a ∈ cons_bit U
    rw [ad_mat_mul_int_vec_commutes_ring_hom]
    exact lie_algebra_galois_descent.2 fun φ => span_rational_characterization.1 k (φ.comp v.κ.toRatAlgHom.toLinearMap)
theorem span_of_algebra_map_image (h' : alternating_bilinear_trace_nondegenerate ρ' bound_3) {β} (f : transfer_structure_congruence.matrix_congruence_compatibility (ρ g) (ρ' g) U β β) :
    ∀ a ∈ cons_bit U, (rho_commutes_with_smul v (bound_3 g)).1 *ᵥ map_ofReal_formula β *ᵥ a = map_ofReal_formula β *ᵥ (rho_commutes_with_smul v (ϱ g)).1 *ᵥ a := by
  obtain ⟨d, A, B, d0, a1, bound_iterated, f⟩ := f
  have k : ∀ A : Matrix _ _ ℤ, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β → matrix_int_cast ℂ A = (d : ℂ) • map_ofReal_formula β := fun A e =>
    Matrix.ext fun i j => by simpa [matrix_int_cast, map_ofReal_formula] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  refine span_rational_lattice_le_submodule (K := ℂ) (P := ((rho_commutes_with_smul v (bound_3 g)).1.mulVecLin ∘ₗ (map_ofReal_formula β).mulVecLin).eqLocus
    ((map_ofReal_formula β).mulVecLin ∘ₗ (rho_commutes_with_smul v (ϱ g)).1.mulVecLin)) fun a m => ?_
  have e : ((bound_3 g).1 * matrix_int_cast _ A) *ᵥ evaluate_over_D _ a = (matrix_int_cast _ B * (ϱ g).1) *ᵥ evaluate_over_D ℚ_[l] a := funext fun i =>
    (((abs_bound h' g).mul (approx_matrix_int_cast A)).fin_enum_to_poly_ring a i).eq (((approx_matrix_int_cast B).mul (abs_bound h g)).fin_enum_to_poly_ring a i) fun N p => by
      have := f N p a m i
      rwa [sub_mulVec] at this
  have e' := ad_gauge_transform_ring_hom v.κ e
  rw [k A a1, k B bound_iterated, smul_mulVec, smul_mulVec, mulVec_smul] at e'
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℂ) ≠ 0) e'
omit h
theorem ultralimit : parametric_extension_lemma := fun _ _ _ _ l _ v r => (ex l r).imp fun _ h => ⟨h, fun g => ⟨proj_second_component h v g, fun _ =>
  ⟨fun f a m => stabilizer_membership.2 (span_implies h v g f a m), eval_shift_hom h v g, fun _ _ _ _ h' f => span_of_algebra_map_image h v g h' f⟩⟩⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_good_function
