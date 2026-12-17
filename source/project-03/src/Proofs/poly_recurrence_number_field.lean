import Proofs.conjugate_approximation
import Proofs.cyclic_iterate_formula
import Proofs.root_multiplicity_divisibility
import Proofs.bounded_height_lattice_predicates
import Proofs.divided_difference_polynomials
import Proofs.algebraic_integer_height
import Proofs.bounded_integral_height
import Proofs.computable_nat_functions_2
import Proofs.torsion_order_bounds

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

theorem constructed_poly_monic_degree_k {k : ℕ} (a : Fin k → ℤ) :
    (characteristic_polynomial_height_and_lattice_definitions a).Monic ∧ (characteristic_polynomial_height_and_lattice_definitions a).natDegree = k := by
  have hlt := degree_sum_fin_lt (fun i : Fin k => (a i : ℚ))
  refine ⟨monic_X_pow_sub hlt, ?_⟩
  unfold characteristic_polynomial_height_and_lattice_definitions
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

theorem reversed_poly_map_commutes {k : ℕ} (a : Fin k → ℤ) (F : Type*) [Field F] [CharZero F] :
    (char_poly_from_coeffs k fun i => a (Fin.rev i)).map (Int.castRingHom F) =
      (characteristic_polynomial_height_and_lattice_definitions a).map (algebraMap ℚ F) := by
  unfold char_poly_from_coeffs characteristic_polynomial_height_and_lattice_definitions
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, eq_intCast, map_intCast]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem recurrence_preserved_under_ring_cast {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (h : satisfies_linear_recurrence a u)
    (R : Type*) [CommRing R] : linear_recurrence k (fun i => a (Fin.rev i)) fun m => (u m : R) := by
  intro m
  simp only
  rw [h m]
  push_cast
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem power_2d_d_plus_1_monotone_exponential_and_computability_lemmas {a b : ℕ} (h : a ≤ b) : power_2d_d_plus_1 a ≤ power_2d_d_plus_1 b := by
  unfold power_2d_d_plus_1
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem root_of_unity_order_divides_factorial {K : Type} [Field K] [NumberField K] {k : ℕ}
    (hK : Module.finrank ℚ K ≤ k.factorial) {ζ : K} (hζ : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) :
    ζ ^ double_factorial_bound_height_and_lattice_definitions k = 1 := by
  obtain ⟨L, l_pos, h_exp_growth, h_forall_b_y⟩ := torsion_order_bound_in_number_fields K
  obtain ⟨d, hd⟩ := Nat.dvd_factorial l_pos (h_exp_growth.trans (power_2d_d_plus_1_monotone_exponential_and_computability_lemmas hK))
  rw [double_factorial_bound_height_and_lattice_definitions, hd, pow_mul, h_forall_b_y ζ hζ, one_pow]

theorem existence_number_field_decomposition {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : bounded_nonzero_poly_sequence k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (n : ℕ)
      (α : Fin n → K) (μ : Fin n → ℕ) (D : K) (P : Fin n → K[X]),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective α ∧ (∀ i, α i ≠ 0) ∧ (∀ i, bounded_integral_element_height_and_lattice_definitions (H + 1) (α i)) ∧
      ∑ i, μ i = k ∧ (∀ i, 0 < μ i) ∧ (∀ i, ∃ j, α j = τ (α i) ∧ μ j = μ i) ∧ D ≠ 0 ∧
      bounded_integral_element_height_and_lattice_definitions (factorial_power_bound_height_and_lattice_definitions_3 k H) D ∧ (∀ i, (P i).natDegree < μ i) ∧
      (∀ i j, bounded_integral_element_height_and_lattice_definitions (factorial_power_bound_height_and_lattice_definitions_3 k H) ((P i).coeff j)) ∧
      ∀ m, D * (u m : K) = weighted_polynomial_eval_sum α P m := by
  classical
  obtain ⟨hrec, h0, ha, hu0⟩ := hu
  obtain ⟨hfm, h_eq_aeval⟩ := constructed_poly_monic_degree_k a
  set f := characteristic_polynomial_height_and_lattice_definitions a with hf
  have hsplit : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  have h_finite_dim_field : IsSplittingField ℚ M f := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M f
  have : NumberField M := NumberField.mk
  have total_coeff_degree : Module.finrank ℚ M ≤ k.factorial := by
    rw [(IsSplittingField.algEquiv M f).toLinearEquiv.finrank_eq]
    have : CharZero f.SplittingField :=
      charZero_of_injective_algebraMap (algebraMap ℚ f.SplittingField).injective
    have h_splits_2 : (f.map (algebraMap ℚ f.SplittingField)).Splits := SplittingField.splits f
    have : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨h_splits_2⟩
    have : IsGalois ℚ f.SplittingField := { }
    have h1 : Nat.card f.Gal = Module.finrank ℚ f.SplittingField :=
      IsGalois.card_aut_eq_finrank ℚ f.SplittingField
    rw [← h1]
    calc Nat.card f.Gal ≤ Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective f _)
      _ = (Nat.card (f.rootSet f.SplittingField)).factorial := Nat.card_perm
      _ ≤ k.factorial := Nat.factorial_le (by
          rw [← h_eq_aeval, Nat.card_coe_set_eq]; exact ncard_rootSet_le f _)
  let c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have hconj : ∀ x ∈ M, starRingEnd ℂ x ∈ M := by
    intro x hx
    have is_unit_preserved_under_ring_map : M.map c ≤ M := by
      change (IntermediateField.adjoin ℚ (f.rootSet ℂ)).map c ≤ _
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet] at hz ⊢
      refine ⟨hz.1, ?_⟩
      rw [Polynomial.aeval_algHom_apply, hz.2, map_zero]
    exact is_unit_preserved_under_ring_map ⟨x, hx, rfl⟩
  let σ : M →+* ℂ := (IntermediateField.val M).toRingHom
  let τ : M →+* M := ((starRingEnd ℂ).comp σ).codRestrict M (fun x => hconj _ x.2)
  have hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x) := fun x => rfl
  set g := f.map (algebraMap ℚ M) with hg
  have h_splits_3 : g.Splits := IsSplittingField.splits M f
  have h_nat_degree_le_p : g.natDegree = k := by rw [hg, natDegree_map, h_eq_aeval]
  have h_card_eq_5 : Multiset.card g.roots = k := by rw [← h_splits_3.natDegree_eq_card_roots, h_nat_degree_le_p]
  have hg0 : g ≠ 0 := (hfm.map (algebraMap ℚ M)).ne_zero
  have alg_elem_in_bot_over_alg_closed : (char_poly_from_coeffs k fun i => a (Fin.rev i)).map (Int.castRingHom M) = g :=
    reversed_poly_map_commutes a M
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ x : M, aeval x (char_poly_from_coeffs k fun i => a (Fin.rev i)) = g.eval x := fun x => by
    rw [← alg_elem_in_bot_over_alg_closed]; exact (eval_map_algebraMap _ _).symm
  let S := g.roots.toFinset
  let e := S.equivFin.symm
  let α : Fin S.card → M := fun s => e s
  have hinj : Function.Injective α := Subtype.val_injective.comp e.injective
  have bounded_integral_power_and_root : ∀ s, g.eval (α s) = 0 := fun s =>
    (mem_roots hg0).1 (Multiset.mem_toFinset.1 (e s).2)
  have kernel_nonzero : ∀ s, α s ≠ 0 := fun s h => by
    have := bounded_integral_power_and_root s
    rw [h, ← coeff_zero_eq_eval_zero, hg, coeff_map] at this
    exact h0 ((map_eq_zero_iff _ (algebraMap ℚ M).injective).1 this)
  have h_log_bound_12 : ∀ s, bounded_integral_element_height_and_lattice_definitions (H + 1) (α s) := fun s =>
    algebraic_integer_height_bound_holds M k H _ (fun i => ha _) (α s) (by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact bounded_integral_power_and_root s)
  let μ : Fin S.card → ℕ := fun s => g.roots.count (α s)
  have hμ : ∑ s, μ s = k := by
    rw [← h_card_eq_5, ← Multiset.toFinset_sum_count_eq,
      ← Finset.sum_coe_sort S (fun b => g.roots.count b)]
    exact Equiv.sum_comp e (fun b : S => g.roots.count (b : M))
  have mu_pos : ∀ s, 0 < μ s := fun s => Multiset.count_pos.2 (Multiset.mem_toFinset.1 (e s).2)
  obtain ⟨D, P, hD, h_param_power_bound, h_divides_2, hPc, hPe⟩ := main_implication_result_height_and_lattice_definitions polynomial_vandermonde_uniqueness_instance M k H _ α
    μ (fun i : Fin k => u i) hinj kernel_nonzero h_log_bound_12 hμ (fun i => hu0 i i.2)
  have h_find_spec_2 : ∀ s, (P s).natDegree < μ s := fun s => by
    by_cases h : P s = 0
    · simp [h, mu_pos s]
    · exact (natDegree_lt_iff_degree_lt h).2 (h_divides_2 s)
  have h1 : linear_recurrence k (fun i => a (Fin.rev i)) fun m => D * (u m : M) := by
    intro m
    have := recurrence_preserved_under_ring_cast hrec M m
    simp only at this ⊢
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have exp_nilpotent_intertiner : ∀ m : ℕ, weighted_polynomial_eval_sum α P m =
      ∑ s, ∑ j ∈ Finset.range (μ s), (P s).coeff j * ((m : M) ^ j * α s ^ m) := by
    intro m
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eval_eq_sum_range' (h_find_spec_2 s), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : linear_recurrence k (fun i => a (Fin.rev i)) (weighted_polynomial_eval_sum α P) := by
    intro m
    simp only [exp_nilpotent_intertiner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := root_multiplicity_divisibility_main M k (fun i => a (Fin.rev i)) (α s) (μ s) (kernel_nonzero s)
      (by rw [alg_elem_in_bot_over_alg_closed]; simp only [μ]; rw [count_roots]; exact pow_rootMultiplicity_dvd _ _) j
      (Finset.mem_range.1 hj) m
    simp only at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have cubic_diophantine_bound_for_helper_fn := main_theorem_40.2 M k (fun i => a (Fin.rev i)) _ _ h1 h2
    (fun m hm => hPe ⟨m, hm⟩)
  have h_card_bound_53 : g.map τ = g := by
    rw [hg, Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have tau_exists : ∀ x : M, g.eval x = 0 → g.eval (τ x) = 0 := fun x hx => by
    rw [← h_card_bound_53, eval_map, eval₂_hom, hx, map_zero]
  have h_root_count_eq : ∀ x : M, g.roots.count (τ x) = g.roots.count x := fun x => by
    have is_unit_preserved_under_ring_map : g.roots.map τ = g.roots := by
      rw [roots_map_of_injective_of_card_eq_natDegree τ.injective (by rw [h_card_eq_5, h_nat_degree_le_p]), h_card_bound_53]
    calc g.roots.count (τ x) = (g.roots.map τ).count (τ x) := by rw [is_unit_preserved_under_ring_map]
      _ = g.roots.count x := Multiset.count_map_eq_count' _ _ τ.injective x
  have h_tau_ne_zero_2 : ∀ s, ∃ t, α t = τ (α s) ∧ μ t = μ s := fun s => by
    have hm : τ (α s) ∈ S := Multiset.mem_toFinset.2 ((mem_roots hg0).2 (tau_exists _ (bounded_integral_power_and_root s)))
    have hα : α (e.symm ⟨τ (α s), hm⟩) = τ (α s) := by simp [α]
    refine ⟨e.symm ⟨τ (α s), hm⟩, hα, ?_⟩
    simp only [μ]
    rw [hα, h_root_count_eq]
  exact ⟨M, inferInstance, inferInstance, σ, τ, S.card, α, μ, D, P, total_coeff_degree, hστ, hinj, kernel_nonzero, h_log_bound_12, hμ,
    mu_pos, h_tau_ne_zero_2, hD, h_param_power_bound, h_find_spec_2, hPc, fun m => congrFun cubic_diophantine_bound_for_helper_fn m⟩


theorem monotone_in_radius_height_and_lattice_definitions {K : Type*} [Field K] {R R' : ℝ} {x : K} (h : R ≤ R')
    (hx : bounded_integral_element_height_and_lattice_definitions R x) : bounded_integral_element_height_and_lattice_definitions R' x :=
  ⟨hx.1, fun φ => (hx.2 φ).trans h⟩

theorem ring_hom_commutes_with_weighted_polynomial_eval_sum {F E : Type*} [Field F] [Field E] (φ : F →+* E) {n : ℕ} (α : Fin n → F)
    (P : Fin n → F[X]) (m : ℕ) :
    φ (weighted_polynomial_eval_sum α P m) = weighted_polynomial_eval_sum (fun i => φ (α i)) (fun i => (P i).map φ) m := by
  unfold weighted_polynomial_eval_sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, eval_map, ← map_natCast φ m, eval₂_hom]

def combined_bound_k_H (k H : ℕ) : ℕ :=
  factorial_power_bound_height_and_lattice_definitions_3 k H + (H + 1) ^ double_factorial_bound_height_and_lattice_definitions k + composed_bound_nm k H

theorem number_field_approximation_with_height_bound_is_primrec : number_field_approximation_with_height_bound_exponential_and_computability_lemmas combined_bound_k_H := by
  intro k H a u hu
  obtain ⟨K, _, _, σ, τ, n, α, μ, D, P, total_coeff_degree, hστ, hinj, kernel_nonzero, h_log_bound_12, hμ, mu_pos, -, hD, h_param_power_bound, h_find_spec_2,
    hPc, hPe⟩ := existence_number_field_decomposition hu
  refine ⟨K, inferInstance, inferInstance, σ, τ, total_coeff_degree, hστ, fun r hr => ?_⟩
  have hL : 0 < double_factorial_bound_height_and_lattice_definitions k := Nat.factorial_pos _
  have mem_support_sum : ∀ i, μ i ≤ k := fun i =>
    hμ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hnk : n ≤ k := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i, μ i := Finset.sum_le_sum fun i _ => mu_pos i
      _ = k := hμ
  obtain ⟨n', β, Q, -, hβ, h_log_height_nonneg_2, -, h_bounded_height_5, hQb, hQe⟩ := periodic_decomposition_existence_height_and_lattice_definitions_2 K k H
    (double_factorial_bound_height_and_lattice_definitions k) (factorial_power_bound_height_and_lattice_definitions_3 k H) n α P hnk hinj kernel_nonzero h_log_bound_12
    (fun i => (h_find_spec_2 i).trans_le (mem_support_sum i)) hPc hL (fun ζ hζ => root_of_unity_order_divides_factorial total_coeff_degree hζ) r hr
  have hB1 : (factorial_power_bound_height_and_lattice_definitions_3 k H : ℝ) ≤ combined_bound_k_H k H := by
    exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have etale_lifting_3 : (((H + 1) ^ double_factorial_bound_height_and_lattice_definitions k : ℕ) : ℝ) ≤ combined_bound_k_H k H := by
    exact_mod_cast (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have p_adic_instances : (mixed_polynomial_bound k H (double_factorial_bound_height_and_lattice_definitions k) (factorial_power_bound_height_and_lattice_definitions_3 k H) : ℝ) ≤
      combined_bound_k_H k H := by
    exact_mod_cast Nat.le_add_left _ _
  have unitary_from_special : σ D ≠ 0 := (map_ne_zero σ).2 hD
  refine ⟨n', β, Q, D, hD, monotone_in_radius_height_and_lattice_definitions hB1 h_param_power_bound,
    fun i => monotone_in_radius_height_and_lattice_definitions etale_lifting_3 (h_bounded_height_5 i),
    fun i j => monotone_in_radius_height_and_lattice_definitions p_adic_instances (hQb i j), ?_, fun i => (map_ne_zero σ).2 (hβ.1 i),
    fun i => ?_, fun m => ?_⟩
  · intro i j h
    by_contra hij
    apply hβ.2 i j hij 1 one_pos
    rw [σ.injective h, pow_one, div_self (hβ.1 j)]
  · exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero unitary_from_special))
      ((Polynomial.map_ne_zero_iff σ.injective).2 (h_log_height_nonneg_2 i))
  · have hσ := congrArg σ ((hPe (double_factorial_bound_height_and_lattice_definitions k * m + r)).trans (hQe m))
    rw [map_mul, map_intCast, ring_hom_commutes_with_weighted_polynomial_eval_sum] at hσ
    unfold weighted_polynomial_eval_sum at hσ ⊢
    simp only [eval_mul, eval_C, mul_assoc, ← Finset.mul_sum]
    rw [← hσ, ← mul_assoc, inv_mul_cancel₀ unitary_from_special, one_mul]

theorem primrec2_pow_gaussian_theta_transformations : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem primrec_factorial_exponential_and_computability_lemmas : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem combined_bound_is_computable : Computable₂ combined_bound_k_H := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => primrec2_pow_gaussian_theta_transformations.to_comp.comp hf hg
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
  have hL : Computable fun p : ℕ × ℕ => double_factorial_bound_height_and_lattice_definitions p.1 :=
    (computability_of_key_bound_functions (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have hC : Computable fun p : ℕ × ℕ => factorial_power_bound_height_and_lattice_definitions_3 p.1 p.2 := by
    unfold factorial_power_bound_height_and_lattice_definitions_3
    exact mul (primrec_factorial_exponential_and_computability_lemmas.to_comp.comp hk)
      (pow (mul (pow hk hk) (pow (add hH (.const 1)) hk)) hk)
  have hS : Computable fun p : ℕ × ℕ => composed_bound_nm p.1 p.2 := by
    unfold composed_bound_nm mixed_polynomial_bound
    exact mul (mul (mul (pow hk (.const 2)) (pow (add hH (.const 1)) hL))
      (pow (mul (.const 2) hL) hk)) hC
  exact add (add hC (pow (add hH (.const 1)) hL)) hS

theorem exists_computable_height_bound_function_exponential_and_computability_lemmas_3 : exists_computable_height_bound_function_exponential_and_computability_lemmas_2 :=
  ⟨combined_bound_k_H, combined_bound_is_computable, number_field_approximation_with_height_bound_is_primrec⟩

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
