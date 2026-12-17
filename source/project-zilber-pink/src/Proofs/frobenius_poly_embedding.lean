import Mathlib

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
open Matrix

section filtered_ring_structure_witt_verschiebung_filtration
variable {W : Type} [CommRing W]
open Polynomial
def pair_element (W : Type) [CommRing W] : W[X] →+* MvPowerSeries (Fin 1) W := eval₂RingHom MvPowerSeries.C (MvPowerSeries.X 0)
theorem poly_to_mvps_maps_constant (a : W) : pair_element W (C a) = MvPowerSeries.C a := eval₂_C _ _
theorem poly_to_mvps_maps_X : pair_element W X = MvPowerSeries.X 0 := eval₂_X _ _
theorem reindexed_product_function (s : Fin 1 →₀ ℕ) : s = Finsupp.single 0 (s 0) := Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
theorem mvps_coeff_of_univariate (q : W[X]) (s : Fin 1 →₀ ℕ) : MvPowerSeries.coeff s (pair_element W q) = q.coeff (s 0) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, coeff_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, poly_to_mvps_maps_constant, poly_to_mvps_maps_X, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, coeff_C_mul,
      coeff_X_pow]
    congr 2
    exact propext ⟨fun e => by rw [e, Finsupp.single_eq_same], fun e => e ▸ reindexed_product_function s⟩
theorem constant_coeff_comp_eq_eval_zero : MvPowerSeries.constantCoeff.comp (pair_element W) = evalRingHom 0 := Polynomial.ringHom_ext (by simp [poly_to_mvps_maps_constant]) (by simp [poly_to_mvps_maps_X])
def embed_to_r_vector (p : ℕ) (σ : W →+* W) : W[X] →+* W[X] := eval₂RingHom (C.comp σ) (X ^ p)
theorem frobenius_like_nat_degree_bound (p : ℕ) (σ : W →+* W) (q : W[X]) : (embed_to_r_vector p σ q).natDegree ≤ q.natDegree * p := by
  rw [show embed_to_r_vector p σ = (expand W p : W[X] →+* W[X]).comp (mapRingHom σ) from Polynomial.ringHom_ext (by simp [embed_to_r_vector]) (by simp [embed_to_r_vector])]
  exact (natDegree_expand p _).trans_le (Nat.mul_le_mul_right _ natDegree_map_le)
theorem frobenius_like_eval_one_commutes (p : ℕ) (σ : W →+* W) : (evalRingHom 1).comp (embed_to_r_vector p σ) = σ.comp (evalRingHom 1) :=
  Polynomial.ringHom_ext (by simp [embed_to_r_vector]) (by simp [embed_to_r_vector])
theorem mvps_hom_factors_through_univariate {p : ℕ} {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W}
    (x : ∀ i, φ (.X i) = .X i ^ p) (c : ∀ a, φ (.C a) = .C (σ a)) : φ.comp (pair_element W) = (pair_element W).comp (embed_to_r_vector p σ) :=
  Polynomial.ringHom_ext (by simp [embed_to_r_vector, poly_to_mvps_maps_constant, c]) (by simp [embed_to_r_vector, poly_to_mvps_maps_X, x])
theorem const_dvd_iff_coeff_dvd {a : W} {f : MvPowerSeries (Fin 1) W} : .C a ∣ f ↔ ∀ j, a ∣ MvPowerSeries.coeff (Finsupp.single 0 j) f := by
  refine ⟨fun ⟨g, e⟩ j => ⟨_, by rw [e, MvPowerSeries.coeff_C_mul]⟩, fun h => ?_⟩
  choose g e using h
  exact ⟨fun s => g (s 0), MvPowerSeries.ext fun s => ((congrArg (MvPowerSeries.coeff · f) (reindexed_product_function s)).trans (e _)).trans
    (MvPowerSeries.coeff_C_mul s (fun s => g (s 0)) a).symm⟩
theorem const_dvd_implies_dvd_eval_one {a : W} {q : W[X]} (h : .C a ∣ pair_element W q) : a ∣ q.eval 1 := by
  obtain ⟨g, rfl⟩ := (C_dvd_iff_dvd_coeff a q).2 fun j => by simpa [mvps_coeff_of_univariate] using const_dvd_iff_coeff_dvd.1 h j
  simp
def cyclic_vector_property_cartan_subalgebra_spectral (d : ℕ) (f : MvPowerSeries (Fin 1) W) : Prop := ∃ q : W[X], q.natDegree ≤ d ∧ pair_element W q = f
variable {d d' : ℕ} {f g : MvPowerSeries (Fin 1) W}
theorem is_poly_of_degree_le_iff_coeff_zero : cyclic_vector_property_cartan_subalgebra_spectral d f ↔ ∀ s : Fin 1 →₀ ℕ, d < s 0 → MvPowerSeries.coeff s f = 0 := by
  refine ⟨fun ⟨q, a, e⟩ s h => by rw [← e, mvps_coeff_of_univariate, coeff_eq_zero_of_natDegree_lt (a.trans_lt h)], fun h =>
    ⟨∑ j ∈ Finset.range (d + 1), monomial j (MvPowerSeries.coeff (Finsupp.single 0 j) f), natDegree_sum_le_of_forall_le _ _ fun j a =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 a)), MvPowerSeries.ext fun s => ?_⟩⟩
  simp only [mvps_coeff_of_univariate, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with a
  · rw [← reindexed_product_function]
  · exact (h s (by omega)).symm
theorem cyclic_vector_property_cartan_subalgebra_spectral.mono (a : cyclic_vector_property_cartan_subalgebra_spectral d f) (h : d ≤ d') : cyclic_vector_property_cartan_subalgebra_spectral d' f := a.imp fun _ b => ⟨b.1.trans h, b.2⟩
theorem const_is_poly_of_degree_le (a : W) : cyclic_vector_property_cartan_subalgebra_spectral d (.C a : MvPowerSeries (Fin 1) W) := ⟨C a, by simp, poly_to_mvps_maps_constant a⟩
theorem int_cast_is_poly_of_degree_le (a : ℤ) : cyclic_vector_property_cartan_subalgebra_spectral d (a : MvPowerSeries (Fin 1) W) := ⟨a, by simp, map_intCast _ a⟩
theorem cyclic_vector_property_cartan_subalgebra_spectral.add (a : cyclic_vector_property_cartan_subalgebra_spectral d f) (b : cyclic_vector_property_cartan_subalgebra_spectral d g) : cyclic_vector_property_cartan_subalgebra_spectral d (f + g) :=
  let ⟨q, a, e⟩ := a; let ⟨q', b, e'⟩ := b; ⟨q + q', natDegree_add_le_of_degree_le a b, by rw [map_add, e, e']⟩
theorem cyclic_vector_property_cartan_subalgebra_spectral.mul (a : cyclic_vector_property_cartan_subalgebra_spectral d f) (b : cyclic_vector_property_cartan_subalgebra_spectral d' g) : cyclic_vector_property_cartan_subalgebra_spectral (d + d') (f * g) :=
  let ⟨q, a, e⟩ := a; let ⟨q', b, e'⟩ := b; ⟨q * q', natDegree_mul_le_of_le a b, by rw [map_mul, e, e']⟩
theorem vanishing_sum {ι : Type} (s : Finset ι) {u : ι → MvPowerSeries (Fin 1) W} (h : ∀ i, cyclic_vector_property_cartan_subalgebra_spectral d (u i)) : cyclic_vector_property_cartan_subalgebra_spectral d (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => cyclic_vector_property_cartan_subalgebra_spectral.add) (by simpa using int_cast_is_poly_of_degree_le 0) fun i _ => h i
theorem vanishing_prod {ι : Type} (s : Finset ι) {u : ι → MvPowerSeries (Fin 1) W} (h : ∀ i, cyclic_vector_property_cartan_subalgebra_spectral d (u i)) : cyclic_vector_property_cartan_subalgebra_spectral (s.card * d) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using int_cast_is_poly_of_degree_le 1
  | insert i s a ih => rw [Finset.prod_insert a, Finset.card_insert_of_notMem a, add_comm, add_mul, one_mul]; exact (h i).mul ih
theorem cyclic_vector_property_cartan_subalgebra_spectral.apply_group_element_at_index {p : ℕ} {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W}
    (e : φ.comp (pair_element W) = (pair_element W).comp (embed_to_r_vector p σ)) (a : cyclic_vector_property_cartan_subalgebra_spectral d f) (N : ℕ) : cyclic_vector_property_cartan_subalgebra_spectral (d * p ^ N) ((φ ^ N) f) := by
  induction N with
  | zero => simpa using a
  | succ N ih =>
    obtain ⟨q, b, c⟩ := ih
    exact ⟨embed_to_r_vector p σ q, (frobenius_like_nat_degree_bound p σ q).trans (by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ b), by
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ← c]; exact (RingHom.congr_fun e q).symm⟩
variable {n : ℕ} {M M' : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin 1) W)}
theorem mul_reverses_order (a : ∀ i j, cyclic_vector_property_cartan_subalgebra_spectral d (M i j)) (b : ∀ i j, cyclic_vector_property_cartan_subalgebra_spectral d' (M' i j)) (i j) : cyclic_vector_property_cartan_subalgebra_spectral (d + d') ((M * M') i j) :=
  vanishing_sum Finset.univ fun k => (a i k).mul (b k j)
theorem conj_det_norm_eq (a : ∀ i j, cyclic_vector_property_cartan_subalgebra_spectral d (M i j)) : cyclic_vector_property_cartan_subalgebra_spectral (n * d) M.det := by
  rw [det_apply']
  exact vanishing_sum _ fun σ => by simpa using (int_cast_is_poly_of_degree_le (d := 0) _).mul (vanishing_prod Finset.univ fun i => a (σ i) i)
theorem valuation_matrix_adjugate_entry (a : ∀ i j, cyclic_vector_property_cartan_subalgebra_spectral d (M i j)) (i j) : cyclic_vector_property_cartan_subalgebra_spectral (n * d) (M.adjugate i j) := by
  rw [adjugate_apply]
  refine conj_det_norm_eq fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using int_cast_is_poly_of_degree_le 1, by simpa using int_cast_is_poly_of_degree_le 0, a u v]
theorem valuation_polynomial_embedding {q : W[X]} : cyclic_vector_property_cartan_subalgebra_spectral d (pair_element W q) ↔ q.natDegree ≤ d := ⟨fun h => natDegree_le_iff_coeff_eq_zero.2 fun j a => by
  simpa [mvps_coeff_of_univariate] using is_poly_of_degree_le_iff_coeff_zero.1 h (Finsupp.single 0 j) (by simpa using a), fun h => ⟨q, h, rfl⟩⟩
end filtered_ring_structure_witt_verschiebung_filtration

theorem exists_gamma_beta_factorization {k : Type} [Field k] {n : ℕ} (S : Fin n → Prop) [DecidablePred S] {d : Fin n → k} {P g κ κ' : Matrix (Fin n) (Fin n) k}
    (hP : P = diagonal fun i => if S i then 1 else 0) (hg : IsUnit g.det) (h : IsUnit κ.det) (h' : IsUnit κ'.det)
    (z : ∀ i j, κ' i j = 0 → κ i j = 0) (e : P * g * κ = κ' * diagonal d) :
    IsUnit ((P * g).submatrix (fun i : {i // S i} => i.1) fun i => i.1).det := by
  have a : ∀ i, ¬ S i → ∀ j, (κ * diagonal d⁻¹ * κ'⁻¹ : Matrix _ _ k) i j = 0 := fun i s j => (mul_apply ..).trans <| Finset.sum_eq_zero fun c _ => by
    have := congrFun₂ e i c
    rw [mul_assoc, hP, diagonal_mul, ite_eq_right s, zero_mul, mul_diagonal, eq_comm, mul_eq_zero] at this
    rw [mul_diagonal]
    rcases this with t | t
    · rw [z _ _ t, zero_mul, zero_mul]
    · rw [Pi.inv_apply, t, _root_.inv_zero, mul_zero, zero_mul]
  have b : P * g * (κ * diagonal d⁻¹ * κ'⁻¹) * P = P := by
    have : diagonal d * diagonal d⁻¹ * diagonal d = diagonal d := by
      simp only [diagonal_mul_diagonal]; congr; ext i; exact mul_inv_mul_cancel _
    rw [← mul_nonsing_inv_cancel_right (g * κ) (_ * P) (det_mul g κ ▸ hg.mul h), mul_assoc _ P, ← mul_assoc P, ← mul_assoc (P * g),
      ← mul_assoc (P * g), e, mul_assoc _ κ'⁻¹, nonsing_inv_mul_cancel_left _ _ h', mul_assoc κ', mul_assoc κ', this, ← e, mul_assoc P,
      mul_nonsing_inv_cancel_right _ _ (det_mul g κ ▸ hg.mul h)]
  refine isUnit_det_of_right_inverse (B := (κ * diagonal d⁻¹ * κ'⁻¹).submatrix (fun i : {i // S i} => i.1) fun i => i.1) (Matrix.ext fun i j => ?_)
  have c := congrFun₂ b i j
  generalize κ * diagonal d⁻¹ * κ'⁻¹ = M at a c
  generalize P * g = G at c
  rw [hP, mul_diagonal, ite_eq_left j.2, mul_one, mul_apply, ← Fintype.sum_subtype_add_sum_subtype S,
    Finset.sum_eq_zero (f := fun i : {i // ¬ S i} => _) fun b _ => by rw [a _ b.2, mul_zero], add_zero] at c
  refine c.trans ?_
  by_cases q : i = j
  · subst q; simp [i.2]
  · rw [one_apply_ne q, diagonal_apply_ne _ (Subtype.val_injective.ne q)]
theorem submatrix_unit_determinant_local_ring {W K : Type} [CommRing W] [IsLocalRing W] [CommRing K] {ι : W →+* K} (hι : Function.Injective ι) (σ : W →+* W) {n : ℕ}
    (S : Fin n → Prop) [DecidablePred S] {u : Fin n → W} {d : Fin n → K} {g κ : Matrix (Fin n) (Fin n) W} (u1 : ∀ i, S i → u i = 1)
    (u0 : ∀ i, ¬ S i → ¬ IsUnit (u i)) (hg : IsUnit g.det) (h : IsUnit κ.det)
    (e : (diagonal u * g * κ).map ι = (κ.map σ).map ι * diagonal d) :
    IsUnit ((diagonal u * g).submatrix (fun i : {i // S i} => i.1) fun i => i.1).det := by
  have h' : IsUnit (κ.map σ).det := σ.map_det κ ▸ h.map σ
  have D : ((κ.map σ)⁻¹ * (diagonal u * g * κ)).IsDiag := fun i j q => hι (by
    rw [← map_apply (f := ι), Matrix.map_mul, e, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ h', Matrix.map_one _ (map_zero ι) (map_one ι),
      one_mul, diagonal_apply_ne _ q, map_zero])
  let ρ := IsLocalRing.residue W
  have E := congrArg (·.map ρ) (mul_nonsing_inv_cancel_left _ (diagonal u * g * κ) h').symm
  rw [← D.diagonal_diag] at E
  simp only [Matrix.map_mul, diagonal_map (map_zero ρ)] at E
  refine isUnit_of_map_unit ρ _ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, diagonal_map (map_zero ρ)]
  refine exists_gamma_beta_factorization S (congrArg _ (funext fun i => ?_)) (ρ.map_det g ▸ hg.map ρ) (ρ.map_det κ ▸ h.map ρ) (ρ.map_det (κ.map σ) ▸ h'.map ρ) (fun i j z => ?_) E
  · split_ifs with s
    · rw [u1 i s, map_one]
    · exact (IsLocalRing.residue_eq_zero_iff _).2 (u0 i s)
  · exact (IsLocalRing.residue_eq_zero_iff _).2 fun t => (IsLocalRing.residue_eq_zero_iff _).1 z (t.map σ)

theorem six_zero_instance {G P : Type} [Group G] [Group P] (c : G →* P) (e0 e1 : P →* G) (h0 : ∀ x, e0 (c x) = x) (h1 : ∀ x, e1 (c x) = x)
    (K T : Subgroup G) (L : Subgroup P) (large_bound_formula : ∀ x ∈ K, c x ∈ L) (eL : ∀ x ∈ L, e1 x ∈ K) (σ : G →* G) (extend_scalars_submodule_theta_series_lie_algebra : ∀ x, σ x ∈ K ↔ x ∈ K)
    (subspace_family_trivial : ∀ x ∈ T, σ x ∈ T) {μ ν μ' η g g' k₁ k₂ k₀ k j : G} {U V : P} (s : σ μ = μ ∧ σ ν = ν ∧ σ μ' = μ') (cm : μ' * ν = ν * μ')
    (m : g ∈ K ∧ k₁ ∈ K ∧ k₂ ∈ K) (m₀ : k₀ ∈ K ∧ ν⁻¹ * k₀ * ν ∈ K) (mk : k ∈ K ∧ (ν * μ')⁻¹ * k * (ν * μ') ∈ K)
    (three_p_pow_j_pos : j ∈ K ∧ ν⁻¹ * j * ν ∈ K) (mU : U ∈ L ∧ (c ν)⁻¹ * U * c ν ∈ L) (range_e_mulvec_iff_fixed : V ∈ L ∧ (c (ν * μ'))⁻¹ * V * c (ν * μ') ∈ L)
    (t : ν ∈ T ∧ μ' ∈ T ∧ e1 U ∈ T ∧ e1 V ∈ T) (mu_prime_at_base : η = k₁ * ν * k₂) (A_succ2_E1 : η⁻¹ * (g⁻¹ * μ) * σ η = g'⁻¹ * μ)
    (E2 : k₁⁻¹ * (g⁻¹ * μ) * σ k₁ = k₀ * σ k * μ' * σ j) (upper_sub : e0 U = (j * k₀)⁻¹) (kernel_vanishes_on_range_complement : e0 V = k) :
    ∃ α ∈ L, ∃ β ∈ L, ∃ α' ∈ L, ∃ β' ∈ L, e0 α = 1 ∧ e0 β = 1 ∧ α' = (c η)⁻¹ * α * c η ∧ β' = (c (μ * η))⁻¹ * β * c (μ * η) ∧
      (∃ a b, α = c a * U * c b) ∧ (∃ a b, β = c a * V * c b) ∧ (∃ κ ∈ K, ∃ D ∈ T, μ⁻¹ * ((σ (e1 β))⁻¹ * g * e1 α) * κ = σ κ * D) ∧
      ∃ κ ∈ K, ∃ D ∈ T, μ⁻¹ * (g' * e1 α' * (e1 β')⁻¹) * κ = σ κ * D := by
  obtain ⟨s1, s2, cancellation_mod_three⟩ := s
  have eg : g = μ * σ k₁ * (k₀ * σ k * μ' * σ j)⁻¹ * k₁⁻¹ := by rw [← E2]; group
  have h_teichmuller_eq : g' = μ * (η⁻¹ * (g⁻¹ * μ) * σ η)⁻¹ := by rw [A_succ2_E1]; group
  have y : μ * k₁ * j⁻¹ * μ'⁻¹ ∈ K := (extend_scalars_submodule_theta_series_lie_algebra _).1 (by
    convert mul_mem (mul_mem (mul_mem m.1 m.2.1) m₀.1) ((extend_scalars_submodule_theta_series_lie_algebra k).2 mk.1) using 1
    simp only [map_mul, map_inv, s1, cancellation_mod_three, eg]; group)
  have b' : (c (μ * η))⁻¹ * (c (μ * k₁ * j⁻¹ * μ'⁻¹ * k⁻¹) * V * c (μ * k₁ * j⁻¹ * μ'⁻¹)⁻¹) * c (μ * η) ∈ L := by
    convert mul_mem (mul_mem (large_bound_formula _ (mul_mem (inv_mem (mul_mem three_p_pow_j_pos.2 m.2.2)) (inv_mem mk.2))) range_e_mulvec_iff_fixed.2) (large_bound_formula _ (mul_mem three_p_pow_j_pos.2 m.2.2)) using 1
    simp only [← cm, mu_prime_at_base, map_mul, map_inv]; group
  have D := mul_mem (mul_mem (inv_mem t.2.1) (inv_mem (subspace_family_trivial _ t.2.2.2))) t.2.2.1
  refine ⟨c (k₁ * k₀) * U * c (j * k₁⁻¹), mul_mem (mul_mem (large_bound_formula _ (mul_mem m.2.1 m₀.1)) mU.1) (large_bound_formula _ (mul_mem three_p_pow_j_pos.1 (inv_mem m.2.1))), _,
    mul_mem (mul_mem (large_bound_formula _ (mul_mem y (inv_mem mk.1))) range_e_mulvec_iff_fixed.1) (large_bound_formula _ (inv_mem y)), _, ?_, _, b', ?_, ?_, rfl, rfl, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩,
    ⟨_, mul_mem m.2.1 (inv_mem three_p_pow_j_pos.1), _, D, ?_⟩, _, mul_mem (eL _ b') (inv_mem (mul_mem three_p_pow_j_pos.2 m.2.2)), _,
    mul_mem (mul_mem (inv_mem t.1) D) t.1, ?_⟩
  · convert mul_mem (mul_mem (large_bound_formula _ (mul_mem (inv_mem m.2.2) m₀.2)) mU.2) (large_bound_formula _ (mul_mem three_p_pow_j_pos.2 m.2.2)) using 1
    simp only [mu_prime_at_base, map_mul, map_inv]; group
  · simp only [map_mul, map_inv, h0, upper_sub]; group
  · simp only [map_mul, map_inv, h0, kernel_vanishes_on_range_complement]; group
  · simp only [map_mul, map_inv, h1, s1, cancellation_mod_three, eg]; group
  · simp only [map_mul, map_inv, h1, s1, s2, cancellation_mod_three, h_teichmuller_eq, eg, mu_prime_at_base]; group

section Core
open Polynomial
variable {n : ℕ} {R S R' S' : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
abbrev decision_tree_structure (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
def units_map_matrix (f : R →+* S) : (decision_tree_structure n R)ˣ →* (decision_tree_structure n S)ˣ := Units.map f.mapMatrix.toMonoidHom
theorem units_map_matrix_coe (f : R →+* S) (x : (decision_tree_structure n R)ˣ) : (units_map_matrix f x).1 = x.1.map f := rfl
theorem factorial_power_bound_inductive_growth_and_conjugacy_bounds {f : R →+* S} {g : S →+* S'} {f' : R →+* R'} {g' : R' →+* S'} (e : g.comp f = g'.comp f') (x : decision_tree_structure n R) :
    (x.map f).map g = (x.map f').map g' := Matrix.ext fun i j => RingHom.congr_fun e (x i j)
theorem units_map_matrix_commutes {f : R →+* S} {g : S →+* S'} {f' : R →+* R'} {g' : R' →+* S'} (e : g.comp f = g'.comp f') (x : (decision_tree_structure n R)ˣ) :
    units_map_matrix g (units_map_matrix f x) = units_map_matrix g' (units_map_matrix f' x) := Units.ext (factorial_power_bound_inductive_growth_and_conjugacy_bounds e x.1)
theorem units_map_eval_C_inverse (a : R) (x : (decision_tree_structure n R)ˣ) : units_map_matrix (evalRingHom a) (units_map_matrix C x) = x := Units.ext (Matrix.ext fun _ _ => eval_C)
theorem eval_ring_hom_comp_map_ring_hom (ι : R →+* S) (a : R) : (evalRingHom (ι a)).comp (mapRingHom ι) = ι.comp (evalRingHom a) :=
  Polynomial.ringHom_ext (by simp) (by simp)
theorem map_sum_smul_commutes (f : R →+* S) (a : R) (x : decision_tree_structure n R) : (a • x).map f = f a • x.map f := Matrix.ext fun _ _ => map_mul f _ _
def matrix_degree_bounded (d : ℕ) (x : decision_tree_structure n R[X]) : Prop := ∀ i j, (x i j).natDegree ≤ d
theorem matrix_degree_bounded.digit_weighted_with_piecewise_gamma {d} {x : decision_tree_structure n R[X]} (a : matrix_degree_bounded d x) (i j) : cyclic_vector_property_cartan_subalgebra_spectral d (x.map (pair_element R) i j) := valuation_polynomial_embedding.2 (a i j)
theorem matrix_degree_bounded.mul {d d'} {x y : decision_tree_structure n R[X]} (a : matrix_degree_bounded d x) (b : matrix_degree_bounded d' y) : matrix_degree_bounded (d + d') (x * y) := fun i j =>
  valuation_polynomial_embedding.1 (congrFun₂ (Matrix.map_mul (L := x) (M := y) (f := pair_element R)) i j ▸ mul_reverses_order a.digit_weighted_with_piecewise_gamma b.digit_weighted_with_piecewise_gamma i j :)
theorem constant_matrix_degree_zero (x : decision_tree_structure n R) : matrix_degree_bounded 0 (x.map C) := fun _ _ => (natDegree_C _).le
theorem matrix_degree_bounded.unit_conjugate {d} {x : (decision_tree_structure n R[X])ˣ} (h : matrix_degree_bounded d x.1) (a b : (decision_tree_structure n R)ˣ) : matrix_degree_bounded d (units_map_matrix C a * x * units_map_matrix C b).1 := by
  simpa [units_map_matrix_coe] using ((constant_matrix_degree_zero a.1).mul h).mul (constant_matrix_degree_zero b.1)
theorem matrix_degree_bounded.action_preserves_membership [IsDomain R] {d} {x : (decision_tree_structure n R[X])ˣ} (h : matrix_degree_bounded d x.1) : matrix_degree_bounded (n * d) x⁻¹.1 := fun i j => by
  obtain ⟨r, -, e⟩ := Polynomial.isUnit_iff.1 (isUnits_det_units x).ringInverse
  rw [coe_units_inv, inv_def, Matrix.smul_apply, ← e]
  exact (natDegree_C_mul_le _ _).trans (valuation_polynomial_embedding.1 (congrFun₂ ((pair_element R).map_adjugate x.1) i j ▸ valuation_matrix_adjugate_entry h.digit_weighted_with_piecewise_gamma i j :))
theorem matrix_degree_bounded.of_exists_and_bound {ι : R →+* S} (hι : Function.Injective ι) {d} {x : (decision_tree_structure n R[X])ˣ} (h : matrix_degree_bounded d (units_map_matrix (mapRingHom ι) x).1) : matrix_degree_bounded d x.1 :=
  fun i j => (natDegree_map_eq_of_injective hι _).ge.trans (h i j)

variable {W K : Type} [CommRing W] [Field K] {ι : W →+* K} (hι : Function.Injective ι)
include hι
theorem single_is_conj {a : (decision_tree_structure n W[X])ˣ} (h : units_map_matrix (evalRingHom 0) (units_map_matrix (mapRingHom ι) a) = 1) :
    (a.1.map (pair_element W)).map MvPowerSeries.constantCoeff = 1 := Matrix.map_injective hι (by
  have := congrArg Units.val ((units_map_matrix_commutes (eval_ring_hom_comp_map_ring_hom ι 0) a).symm.trans (map_zero ι ▸ h))
  rw [← constant_coeff_comp_eq_eval_zero] at this
  exact this.trans (Matrix.map_one _ (map_zero ι) (map_one ι)).symm)
theorem galois_image_membership {a a' : (decision_tree_structure n W[X])ˣ} {ξ : (decision_tree_structure n K)ˣ} {x : decision_tree_structure n W} {s : K} (e : x.map ι = s • ξ⁻¹.1)
    (h : units_map_matrix (mapRingHom ι) a' = (units_map_matrix C ξ)⁻¹ * units_map_matrix (mapRingHom ι) a * units_map_matrix C ξ) :
    a'.1.map (pair_element W) * x.map MvPowerSeries.C = x.map MvPowerSeries.C * a.1.map (pair_element W) := by
  have : a'.1 * x.map C = x.map C * a.1 := Matrix.map_injective (f := mapRingHom ι) (Polynomial.map_injective ι hι) (by
    have h := congrArg Units.val (mul_inv_eq_iff_eq_mul.2 h)
    rw [← map_inv] at h
    simp only [Matrix.map_mul]
    rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds (f' := ι) (g' := C) (RingHom.ext fun _ => map_C ι), e, map_sum_smul_commutes, mul_smul_comm, smul_mul_assoc]
    exact congrArg _ h)
  simpa only [Matrix.map_mul, Matrix.map_map, Function.comp_def, poly_to_mvps_maps_constant] using congrArg (·.map (pair_element W)) this
variable [IsLocalRing W] {σ₀ : W →+* W} {σ : K →+* K} (hσ : σ.comp ι = ι.comp σ₀) {p : ℕ} (hp : ¬ IsUnit (p : W))
  (Q : Fin n → Prop) [DecidablePred Q] {u : Fin n → W} (u1 : ∀ i, Q i → u i = 1) (u0 : ∀ i, ¬ Q i → ¬ IsUnit (u i))
  {μ : (decision_tree_structure n K)ˣ} (hμ : (diagonal u).map ι = (p : K) • μ⁻¹.1)
include hσ hp u1 u0 hμ
theorem has_transition {x : (decision_tree_structure n W[X])ˣ} {κ : (decision_tree_structure n W)ˣ} {D : (decision_tree_structure n K)ˣ} (hD : ∃ d, D.1 = diagonal d)
    (e : μ⁻¹ * units_map_matrix ι (units_map_matrix (evalRingHom 1) x) * units_map_matrix ι κ = units_map_matrix σ (units_map_matrix ι κ) * D) : ¬ (p : MvPowerSeries (Fin 1) W) ∣
      (((diagonal u).map MvPowerSeries.C * x.1.map (pair_element W) : decision_tree_structure n _).submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det := fun h => by
  obtain ⟨d, hD⟩ := hD
  refine hp (isUnit_of_dvd_unit ?_ (submatrix_unit_determinant_local_ring hι σ₀ Q (d := (p : K) • d) u1 u0 (isUnits_det_units (units_map_matrix (evalRingHom 1) x)) (isUnits_det_units κ) ?_))
  · have := const_dvd_implies_dvd_eval_one (a := (p : W)) (q := (((diagonal u).map C * x.1).submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) (by
      simpa only [map_natCast, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, Matrix.map_map, Function.comp_def,
        poly_to_mvps_maps_constant] using h)
    rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul] at this
    convert this using 4
    exacts [Matrix.ext fun _ _ => eval_C.symm, rfl]
  · rw [Matrix.map_mul, Matrix.map_mul, hμ, diagonal_smul, ← hD, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds hσ]
    exact congrArg (fun z : (decision_tree_structure n K)ˣ => (p : K) • z.1) e
theorem index_type_constructor {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W} (hφ : φ.comp (pair_element W) = (pair_element W).comp (embed_to_r_vector p σ₀))
    (𝒜 : decision_tree_structure n (MvPowerSeries (Fin 1) W) → Prop) (𝒦 T : Subgroup (decision_tree_structure n K)ˣ) (L : Subgroup (decision_tree_structure n K[X])ˣ)
    (def_index_map : ∀ x ∈ 𝒦, ∃ y, units_map_matrix ι y = x) (lL : ∀ x ∈ L, ∃ y, 𝒜 (y.1.map (pair_element W)) ∧ units_map_matrix (mapRingHom ι) y = x) (h_lattice_le_t : ∀ x ∈ T, ∃ d, x.1 = diagonal d)
    (large_bound_formula : ∀ x ∈ 𝒦, units_map_matrix C x ∈ L) (eL : ∀ x ∈ L, units_map_matrix (evalRingHom 1) x ∈ 𝒦) (extend_scalars_submodule_theta_series_lie_algebra : ∀ x, units_map_matrix σ x ∈ 𝒦 ↔ x ∈ 𝒦) (subspace_family_trivial : ∀ x ∈ T, units_map_matrix σ x ∈ T)
    {ν μ' η k₁ k₂ k₀ k j : (decision_tree_structure n K)ˣ} {g g' : (decision_tree_structure n W)ˣ} {U V : (decision_tree_structure n K[X])ˣ} {γ : decision_tree_structure n W} {z : K} {c : ℕ} (hγ : γ.map ι = z • η⁻¹.1)
    (s : units_map_matrix σ μ = μ ∧ units_map_matrix σ ν = ν ∧ units_map_matrix σ μ' = μ') (cm : μ' * ν = ν * μ')
    (m : units_map_matrix ι g ∈ 𝒦 ∧ k₁ ∈ 𝒦 ∧ k₂ ∈ 𝒦) (m₀ : k₀ ∈ 𝒦 ∧ ν⁻¹ * k₀ * ν ∈ 𝒦) (mk : k ∈ 𝒦 ∧ (ν * μ')⁻¹ * k * (ν * μ') ∈ 𝒦)
    (three_p_pow_j_pos : j ∈ 𝒦 ∧ ν⁻¹ * j * ν ∈ 𝒦) (mU : U ∈ L ∧ (units_map_matrix C ν)⁻¹ * U * units_map_matrix C ν ∈ L) (range_e_mulvec_iff_fixed : V ∈ L ∧ (units_map_matrix C (ν * μ'))⁻¹ * V * units_map_matrix C (ν * μ') ∈ L)
    (t : ν ∈ T ∧ μ' ∈ T ∧ units_map_matrix (evalRingHom 1) U ∈ T ∧ units_map_matrix (evalRingHom 1) V ∈ T) (mu_prime_at_base : η = k₁ * ν * k₂)
    (A_succ2_E1 : η⁻¹ * ((units_map_matrix ι g)⁻¹ * μ) * units_map_matrix σ η = (units_map_matrix ι g')⁻¹ * μ) (E2 : k₁⁻¹ * ((units_map_matrix ι g)⁻¹ * μ) * units_map_matrix σ k₁ = k₀ * units_map_matrix σ k * μ' * units_map_matrix σ j)
    (upper_sub : units_map_matrix (evalRingHom 0) U = (j * k₀)⁻¹) (kernel_vanishes_on_range_complement : units_map_matrix (evalRingHom 0) V = k) (entrywise_differentiability_quadratic_form_factorization : matrix_degree_bounded c U.1) (formal_derivative_lift : matrix_degree_bounded c V.1)
    {Δ : decision_tree_structure n (MvPowerSeries (Fin 1) W)} (hΔ : (diagonal u).map MvPowerSeries.C = Δ) :
    ∃ α α' β β' G G' : decision_tree_structure n (MvPowerSeries (Fin 1) W), (∀ x ∈ ({α, α', β, β'} : Set _), 𝒜 x ∧ x.map MvPowerSeries.constantCoeff = 1) ∧
      α' * γ.map MvPowerSeries.C = γ.map MvPowerSeries.C * α ∧ β' * (γ.map MvPowerSeries.C * Δ) = γ.map MvPowerSeries.C * Δ * β ∧
      G = Δ * ((β.map φ)⁻¹ * g.1.map MvPowerSeries.C * α) ∧ G' * β' = (diagonal u * g'.1).map MvPowerSeries.C * α' ∧
      (¬ (p : MvPowerSeries (Fin 1) W) ∣ (G.submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) ∧
      (¬ (p : MvPowerSeries (Fin 1) W) ∣ (G'.submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) ∧
      (∀ i j, cyclic_vector_property_cartan_subalgebra_spectral (n * c * p + c) (G i j)) ∧ ∀ i j, cyclic_vector_property_cartan_subalgebra_spectral c ((β' * γ.map MvPowerSeries.C : decision_tree_structure n _) i j) := by
  obtain ⟨α, a1, β, bound_iterated, α', a2, β', k_leq_R_bound, a3, card_le_two_pow_T, a_le_t_minus_invR_times_J_with_Q, block_matrix_assembly, ⟨x1, c0_prime_bound, ackermann_bound_by_A⟩, ⟨one_le_y_x, y2, le_two_pow_T⟩, ⟨κ, matrix_right_inverse, D, d1, h1⟩, κ', matrix_left_inverse, D', d2, h2⟩ :=
    six_zero_instance (units_map_matrix C) _ _ (units_map_eval_C_inverse 0) (units_map_eval_C_inverse 1) 𝒦 T L large_bound_formula eL (units_map_matrix σ) extend_scalars_submodule_theta_series_lie_algebra subspace_family_trivial s cm m m₀ mk three_p_pow_j_pos mU range_e_mulvec_iff_fixed t mu_prime_at_base A_succ2_E1 E2 upper_sub kernel_vanishes_on_range_complement
  obtain ⟨α, iterate_ack_four_le_ack_six, rfl⟩ := lL _ a1
  obtain ⟨β, p_adic_quotient_comp, rfl⟩ := lL _ bound_iterated
  obtain ⟨α', a7, rfl⟩ := lL _ a2
  obtain ⟨β', h_bound_le_threshold, rfl⟩ := lL _ k_leq_R_bound
  obtain ⟨κ, rfl⟩ := def_index_map _ matrix_right_inverse
  obtain ⟨κ', rfl⟩ := def_index_map _ matrix_left_inverse
  subst hΔ
  have q : ∀ x : (decision_tree_structure n W[X])ˣ, units_map_matrix (evalRingHom 1) (units_map_matrix (mapRingHom ι) x) = units_map_matrix ι (units_map_matrix (evalRingHom 1) x) := map_one ι ▸ units_map_matrix_commutes (eval_ring_hom_comp_map_ring_hom ι 1)
  have r : ∀ x : decision_tree_structure n W, (x.map C).map (pair_element W) = x.map MvPowerSeries.C := fun _ => Matrix.ext fun _ _ => poly_to_mvps_maps_constant _
  have poly_struct_invariance := (le_two_pow_T ▸ formal_derivative_lift.unit_conjugate one_le_y_x y2 :)
  refine ⟨α.1.map (pair_element W), α'.1.map (pair_element W), β.1.map (pair_element W), β'.1.map (pair_element W), _, _, ?_, galois_image_membership hι hγ a_le_t_minus_invR_times_J_with_Q, ?_, ?_, ?_,
    has_transition hι hσ hp Q u1 u0 hμ (x := (units_map_matrix (embed_to_r_vector p σ₀) β)⁻¹ * units_map_matrix C g * α) (κ := κ) (h_lattice_le_t _ d1) ?_,
    has_transition hι hσ hp Q u1 u0 hμ (x := units_map_matrix C g' * α' * β'⁻¹) (κ := κ') (h_lattice_le_t _ d2) ?_, ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [⟨iterate_ack_four_le_ack_six, single_is_conj hι a3⟩, ⟨a7, single_is_conj hι (by simp [a_le_t_minus_invR_times_J_with_Q, a3])⟩, ⟨p_adic_quotient_comp, single_is_conj hι card_le_two_pow_T⟩, ⟨h_bound_le_threshold, single_is_conj hι (by simp [block_matrix_assembly, card_le_two_pow_T])⟩]
  · rw [← Matrix.map_mul]
    exact galois_image_membership hι (s := z * p) (by rw [Matrix.map_mul, hγ, hμ, smul_mul_smul_comm, _root_.mul_inv_rev, Units.val_mul]) block_matrix_assembly
  · rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds hφ, ← r g, ← units_map_matrix_coe, ← units_map_matrix_coe, ← units_map_matrix_coe, ← coe_units_inv, map_mul, map_mul, map_inv]; rfl
  · rw [mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, Matrix.map_mul, units_map_matrix_coe, r, Matrix.map_mul, mul_assoc]
  · simpa only [map_mul, map_inv, units_map_eval_C_inverse, q, units_map_matrix_commutes (frobenius_like_eval_one_commutes p σ₀), units_map_matrix_commutes hσ] using h1
  · simpa only [map_mul, map_inv, units_map_eval_C_inverse, q] using h2
  · rw [← r, ← Matrix.map_mul, ← map_inv]
    have := (constant_matrix_degree_zero (diagonal u)).mul ((matrix_degree_bounded.mul (x := (units_map_matrix (embed_to_r_vector p σ₀) β⁻¹).1) (fun i j => (frobenius_like_nat_degree_bound p σ₀ _).trans
      (Nat.mul_le_mul_right p (matrix_degree_bounded.of_exists_and_bound hι (map_inv (units_map_matrix (mapRingHom ι)) β ▸ poly_struct_invariance.action_preserves_membership) i j))) (constant_matrix_degree_zero g.1)).mul (matrix_degree_bounded.of_exists_and_bound hι (ackermann_bound_by_A ▸ entrywise_differentiability_quadratic_form_factorization.unit_conjugate x1 c0_prime_bound)))
    rw [zero_add] at this
    exact this.digit_weighted_with_piecewise_gamma
  · rw [← r, ← Matrix.map_mul]
    exact ((matrix_degree_bounded.of_exists_and_bound hι (by rw [block_matrix_assembly, ← map_inv]; exact poly_struct_invariance.unit_conjugate _ _)).mul (constant_matrix_degree_zero γ)).digit_weighted_with_piecewise_gamma
end Core

section cramer_rule_determinant
variable {S O : Type} [CommRing S] [CommRing O] (ι : S →+* O) {n : ℕ}
theorem val {p : ℕ} (sat : ∀ a, (p : O) ∣ ι a → (p : S) ∣ a) (r : IsRegular (p : O)) (hp : ¬ IsUnit (p : O)) {δ : S} {k : ℕ}
    (h : ι δ ∣ p ^ k) : ∃ (a : ℕ) (s : S), δ = p ^ a * s ∧ ¬ (p : S) ∣ s ∧ ∀ y, ι δ * (p * y) ∈ ι.range → ι s * y ∈ ι.range := by
  classical
  have q : ∀ (a : ℕ) (y : O), p ^ a * y ∈ ι.range → y ∈ ι.range := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      rintro y ⟨v, e⟩
      rw [pow_succ', mul_assoc] at e
      obtain ⟨v, rfl⟩ := sat v ⟨_, e⟩
      exact ih y ⟨v, r.left (by simpa using e)⟩
  have ex : ∃ a, ¬ (p : S) ^ (a + 1) ∣ δ := ⟨k, fun e => hp (isUnit_of_dvd_one (by
    obtain ⟨v, e⟩ := (map_dvd ι e).trans h
    exact ⟨v, (r.pow k).left (by simpa [pow_succ, mul_assoc] using e)⟩))⟩
  obtain ⟨s, e⟩ : (p : S) ^ Nat.find ex ∣ δ := by
    rcases h : Nat.find ex with _ | a
    · simp
    · exact not_not.1 (Nat.find_min ex (by omega))
  refine ⟨_, s, e, fun t => Nat.find_spec ex (by rw [pow_succ]; exact (mul_dvd_mul_left _ t).trans e.symm.dvd), fun y t => q (Nat.find ex + 1) _ ?_⟩
  generalize Nat.find ex = a at e
  convert t using 1
  rw [e, map_mul, map_pow, map_natCast]; ring
theorem det_divides_d_power_n {P A : Matrix (Fin n) (Fin n) S} {h : Fin n → S} {P' E f : Matrix (Fin n) (Fin n) O} {z : Fin n → O} {d : O} (hP : P.map ι = P')
    (PP : P' * P' = P') (schwarz_vanishing_approximation : E * P' = P') (poly_map_2 : E *ᵥ (ι ∘ h) = ι ∘ h + -z) (valuation_subring_compatibility_p_adic_valuation_galois_3 : P' *ᵥ z = z) (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition : P' *ᵥ (ι ∘ h) = 0)
    (k : P' * (A.map ι * E) * P' = P' * (A.map ι * E)) (kf : A.map ι * E * f = d • 1) :
    ι (P * A * P + (1 - P)).det ∣ d ^ n ∧ ∀ i, ι (P * A * P + (1 - P)).det * z i ∈ ι.range := by
  have k' : P' * A.map ι * P' = P' * (A.map ι * E) := by rw [← k, ← mul_assoc, mul_assoc _ E, schwarz_vanishing_approximation]
  have c : (P * A * P + (1 - P)).map ι = P' * A.map ι * P' + (1 - P') := by
    rw [← hP]; simp only [← RingHom.mapMatrix_apply, map_add, map_sub, map_mul, map_one]
  constructor
  · refine ⟨(P' * f * P' + d • (1 - P')).det, ?_⟩
    rw [RingHom.map_det, ← det_mul, RingHom.mapMatrix_apply, c, show d ^ n = (d • (1 : Matrix (Fin n) (Fin n) O)).det by simp]
    congr
    simp only [add_mul, mul_add, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, PP, mul_assoc _ P' P']
    rw [k', mul_assoc P', kf]
    simp [smul_sub, PP]
  · intro i
    have e : (P * A * P + (1 - P)).map ι *ᵥ z = (P * A).map ι *ᵥ (ι ∘ h) := by
      have := congrArg (· *ᵥ (ι ∘ h)) k
      simp only [← mulVec_mulVec, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, poly_map_2, mulVec_zero, mulVec_add, mulVec_neg] at this
      rw [c, Matrix.map_mul, hP]
      simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, valuation_subring_compatibility_p_adic_valuation_galois_3, one_mulVec, sub_self, add_zero]
      exact (add_neg_eq_zero.1 this.symm).symm
    generalize P * A * P + (1 - P) = B at e
    refine ⟨((B.adjugate * (P * A)) *ᵥ h) i, ?_⟩
    rw [ι.map_mulVec, Matrix.map_mul, ← mulVec_mulVec, ← e, mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, map_sum_smul_commutes,
      Matrix.map_one _ (map_zero ι) (map_one ι), smul_mulVec, one_mulVec]
    rfl
end cramer_rule_determinant

section basic_closure_properties
variable {W : Type} [CommRing W] {n p : ℕ}
theorem maximal_ideal_jacobson_unit {I : Ideal W} (m : I.IsMaximal) (j : I ≤ Ideal.jacobson ⊥) {a : W} (h : a ∉ I) : IsUnit a := by
  obtain ⟨y, i, b, e⟩ := m.exists_inv h
  exact isUnit_of_mul_isUnit_right (x := y) (by convert Ideal.mem_jacobson_bot.1 (j b) (-1) using 1; linear_combination e)
theorem det_norm_conj_diag_product {d : ℕ} (P : decision_tree_structure n W) {P' A : decision_tree_structure n (MvPowerSeries (Fin 1) W)} (e : P.map MvPowerSeries.C = P') (h : ∀ i j, cyclic_vector_property_cartan_subalgebra_spectral d (A i j)) :
    cyclic_vector_property_cartan_subalgebra_spectral (n * d) (P' * A * P' + (1 - P')).det := conj_det_norm_eq fun i j => by
  have a : ∀ i j, cyclic_vector_property_cartan_subalgebra_spectral 0 (P' i j) := fun i j => e ▸ const_is_poly_of_degree_le _
  have b : 1 - P' = (1 - P).map MvPowerSeries.C := by rw [← e]; simp only [← RingHom.mapMatrix_apply, map_sub, map_one]
  exact ((mul_reverses_order (mul_reverses_order a h) a i j).mono (by omega)).add (b ▸ const_is_poly_of_degree_le _)
theorem minpoly_degree_le_dim (r : IsRegular (p : W)) {D a j : ℕ} {s : MvPowerSeries (Fin 1) W} (h : cyclic_vector_property_cartan_subalgebra_spectral D ((p : MvPowerSeries (Fin 1) W) ^ a * s))
    (k : ¬ (p : W) ∣ MvPowerSeries.coeff (Finsupp.single 0 j) s) : j ≤ D := not_lt.1 fun c => k (by
  have := is_poly_of_degree_le_iff_coeff_zero.1 h (Finsupp.single 0 j) (by simpa using c)
  rw [← map_natCast MvPowerSeries.C, ← map_pow, MvPowerSeries.coeff_C_mul, (r.pow a).left.mul_left_eq_zero_iff] at this
  exact this ▸ dvd_zero _)
theorem iterated_map_valuation_estimate {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W} (e : φ.comp (pair_element W) = (pair_element W).comp (embed_to_r_vector p σ)) (h : 2 ≤ p)
    {c : ℕ} {G Γ : decision_tree_structure n (MvPowerSeries (Fin 1) W)} (I : ℕ → decision_tree_structure n (MvPowerSeries (Fin 1) W)) (h0 : I 0 = 1) (hs : ∀ N, I (N + 1) = (I N).map φ * G)
    (a : ∀ i j, cyclic_vector_property_cartan_subalgebra_spectral (c * p) (G i j)) (b : ∀ i j, cyclic_vector_property_cartan_subalgebra_spectral c (Γ i j)) (N : ℕ) (i j) : cyclic_vector_property_cartan_subalgebra_spectral (3 * c * p ^ N) ((Γ.map (φ ^ N :) * I N : decision_tree_structure n _) i j) := by
  obtain ⟨D, d, t⟩ : ∃ D, D + 2 * c ≤ 2 * c * p ^ N ∧ ∀ i j, cyclic_vector_property_cartan_subalgebra_spectral D (I N i j) := by
    induction N with
    | zero => exact ⟨0, by simp, fun i j => by
        rw [h0, ← Matrix.map_one _ (map_zero MvPowerSeries.C) (map_one MvPowerSeries.C)]; exact const_is_poly_of_degree_le _⟩
    | succ N ih =>
      obtain ⟨D, d, t⟩ := ih
      exact ⟨D * p + c * p, by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right p d, Nat.mul_le_mul_left c h],
        hs N ▸ mul_reverses_order (fun i j => by simpa using (t i j).apply_group_element_at_index e 1) a⟩
  exact (mul_reverses_order (M := Γ.map (φ ^ N :)) (fun i j => (b i j).apply_group_element_at_index e N) t i j).mono (by nlinarith)
theorem iterate_ring_hom_commute {A B : Type} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) :
    (ψ ^ N).comp τ = τ.comp (φ ^ N) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih, RingHom.comp_assoc]
theorem det_dvd_power_of_product_eq_scalar {M M' : decision_tree_structure n W} {k : ℕ} (e : M * M' = (p : W) ^ k • 1) : M.det ^ n ∣ (p : W) ^ (k * n * n) := by
  rw [pow_mul, pow_mul]
  exact pow_dvd_pow_of_dvd ⟨M'.det, by rw [← det_mul, e]; simp⟩ n
theorem factorial_unit_in_local_ring [IsLocalRing W] (hp : p.Prime) (h : ¬ IsUnit (p : W)) {c : ℕ} (hc : c < p) : IsUnit (c.factorial : W) := by
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt hc)).map (Int.castRingHom W)
  refine isUnit_of_mul_isUnit_right (x := b) ?_
  simpa using (IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun t => h (by simpa using isUnit_of_mul_isUnit_right t)
end basic_closure_properties

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
