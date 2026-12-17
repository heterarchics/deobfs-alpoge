import Proofs.shimura_lattice_theta_series
import Proofs.integral_lattice_valuation
import Proofs.computable_fn_closure

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_spec number_field_discriminant_height_bounds CategoryTheory AlgebraicGeometry

variable {g k c : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem scaled_set_encard_bound_matrix_quadratic_forms_2 (X : shimura_data_matrix_quadratic_forms g k Γ) (c₀ : c ≠ 0) {S T : Set (pair_of_rational_vectors (Fin g) ⧸ X.lattice)}
    (h : ∀ y ∈ S, c • y ∈ T) : S.encard ≤ T.encard * ((c * k) ^ g * (c * k) ^ g : ℕ) := by
  have n₀ : (0 : ℤ) < (c * k : ℕ) := Nat.cast_pos.2 (mul_ne_zero c₀ X.ne_zero).bot_lt
  have sandwich_submodule : ∀ y : pair_of_rational_vectors (Fin g) ⧸ X.lattice, c • y = 0 → ∃ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (c * k), y = (k • project_to_tail b : pair_of_rational_vectors (Fin g)) := by
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨l, hl⟩ := integral_lattice_valuation.membership_via_pair_embedding.1 (X.le ((QuotientAddGroup.eq_zero_iff (c • a)).1 hy))
    let r (z : ℤ) : Fin (c * k) := ⟨(z % (c * k : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ n₀.ne')).2
      (Int.emod_lt_of_pos _ n₀)⟩
    have hr : ∀ (x : ℚ) (z : ℤ), c • x = z →
        x - k • ((r z : ℕ) / (c * k : ℕ) : ℚ) = k • ((z / (c * k : ℕ) : ℤ) : ℚ) := fun x z e => by
      have e₁ : ((r z : ℕ) : ℚ) = z - (c * k : ℕ) * (z / (c * k : ℕ) : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ n₀.ne'), Int.emod_def]
        push_cast
        rfl
      have c₁ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c₀
      have k₁ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 X.ne_zero
      rw [e₁, ← e, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul (α := ℚ)]
      field_simp
      ring
    refine ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    convert X.exponent _ (integral_lattice_valuation.membership_via_pair_embedding.2 ⟨(fun i => l.1 i / (c * k : ℕ), fun i => l.2 i / (c * k : ℕ)), rfl⟩) using 1
    exact Prod.ext (funext fun i => hr _ _ (congrFun (congrArg Prod.fst hl) i))
      (funext fun i => hr _ _ (congrFun (congrArg Prod.snd hl) i))
  let f (x : (pair_of_rational_vectors (Fin g) ⧸ X.lattice) × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (c * k)) : pair_of_rational_vectors (Fin g) ⧸ X.lattice :=
    Function.invFun (c • ·) x.1 + (k • project_to_tail x.2 : pair_of_rational_vectors (Fin g))
  refine (Set.encard_le_encard (t := f '' T ×ˢ Set.univ) fun y hy => ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨b, hb⟩ := sandwich_submodule (y - Function.invFun (c • ·) (c • y)) (by
      rw [smul_sub, show c • Function.invFun (c • ·) (c • y) = c • y from Function.invFun_eq ⟨y, rfl⟩, sub_self])
    exact ⟨(c • y, b), ⟨h y hy, trivial⟩, (sub_eq_iff_eq_add'.1 hb).symm⟩
  · simp [Set.encard_prod]

private def subset_lemma (c B : ℕ → ℕ) (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * x.1 * c (G + x.1), x.2 * (B (G + x.1) + (c (G + x.1) * x.1) ^ G * (c (G + x.1) * x.1) ^ G + 1))

private theorem iterate_step_second_coord_monotone (c B : ℕ → ℕ) (G j : ℕ) (x : ℕ × ℕ) : x.2 ≤ ((subset_lemma c B G)^[j] x).2 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (ih (subset_lemma c B G x))

private theorem iterate_step_computable {c B : ℕ → ℕ} (hc : Computable c) (hB : Computable B) :
    Computable fun G => ((subset_lemma c B G)^[G + 1] (1, 1)).2 :=
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd
  have a : Computable fun x : ℕ × ℕ × ℕ => c (x.1 + x.2.1) := hc.comp (prime_ideal_containment_set.add .fst k)
  have b : Computable fun x : ℕ × ℕ × ℕ => B (x.1 + x.2.1) := hB.comp (prime_ideal_containment_set.add .fst k)
  have p : Computable fun x : ℕ × ℕ × ℕ => (c (x.1 + x.2.1) * x.2.1) ^ x.1 := prime_ideal_containment_set.pow (prime_ideal_containment_set.mul a k) .fst
  prime_ideal_containment_set.snd (prime_ideal_containment_set.iterate (h := subset_lemma c B)
    ((prime_ideal_containment_set.mul (prime_ideal_containment_set.mul k k) a).pair (prime_ideal_containment_set.mul (prime_ideal_containment_set.snd .snd) (prime_ideal_containment_set.add (prime_ideal_containment_set.add b (prime_ideal_containment_set.mul p p)) (.const 1)))) .succ (.const _))

private theorem encard_iterate_lower_bound (restrict : dimension_reduction_via_projection) {c B : ℕ → ℕ} (c₀ : ∀ t, c t ≠ 0)
    (h : ∀ t g k (X : shimura_data_matrix_quadratic_forms g k ⊤), g + k ≤ t → X.greedy_fix.encard ≤ B t ∨
      ∃ p, X.proper_idempotent_structure p (c t) ∧ ∀ y ∈ X.greedy_fix, ∃ a, c t • y = (p a : pair_of_rational_vectors (Fin g)))
    (G j a : ℕ) (X : shimura_data_matrix_quadratic_forms g k ⊤) (hG : g ≤ G) (hj : g < j) :
    a * X.greedy_fix.encard ≤ ((subset_lemma c B G)^[j] (k, a)).2 := by
  induction j generalizing g k a with
  | zero => omega
  | succ j ih =>
    rcases h (G + k) g k X (by omega) with b | ⟨p, hp, inside⟩
    · refine (mul_le_mul_right b _).trans ?_
      rw [← Nat.cast_mul, Nat.cast_le]
      exact (Nat.mul_le_mul_left _ (le_add_right le_self_add)).trans (iterate_step_second_coord_monotone c B G j (subset_lemma c B G (k, a)))
    obtain ⟨g', lt, Y, hY⟩ := restrict g k _ _ X p (c₀ _) hp
    refine le_trans ?_ (ih (subset_lemma c B G (k, a)).2 Y (by omega) (by omega))
    refine (mul_le_mul_right ((scaled_set_encard_bound_matrix_quadratic_forms_2 X (c₀ (G + k)) (T := {y ∈ X.greedy_fix | ∃ a, y = (p a : pair_of_rational_vectors (Fin g))})
      fun y hy => ⟨fun σ => by rw [map_nsmul, hy σ], inside y hy⟩).trans (mul_le_mul_left hY _)) _).trans ?_
    rw [mul_comm Y.greedy_fix.encard, ← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le_add_right (le_add_left ?_)))) _
    have := (mul_ne_zero (c₀ (G + k)) X.ne_zero).bot_lt
    gcongr

private theorem fin_add_order_torsor_encard_le {K : field_structure_def} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : {P : valuation_ring_structure A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    {P : main_structure_unitary_approximation_setup A | IsOfFinAddOrder P ∧ ∀ s : stabilizer_of_intermediate_field K, s • P = P}.encard := by
  refine Set.encard_le_encard_of_injOn (f := valuation_ring_structure.map A (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) rfl)
    (fun P hP => ⟨AddMonoidHom.isOfFinAddOrder _ hP, fun s => valuation_ring_structure.ext ?_⟩) fun P _ Q _ e => valuation_ring_structure.ext ?_
  · change spec_map_of_ring_hom_abelian_variety_classification (s.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ P.additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ P.additive_spec_hom_left_component
    rw [← Category.assoc, spec_map_of_ring_hom_abelian_variety_classification, spec_map_of_ring_hom_abelian_variety_classification, ← Spec.map_comp, ← CommRingCat.ofHom_comp, galois_aut_compatible]
  · have : Flat (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    have : Surjective (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) := ⟨Function.surjective_to_subsingleton _⟩
    have := Flat.epi_of_flat_of_surjective (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
    exact (cancel_epi (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))).1 (congrArg valuation_ring_structure.additive_spec_hom_left_component e)

theorem main_density_existence (start : bounded_fixed_points_existence_matrix_quadratic_forms_3) (induced : fixed_points_monotone_in_index_matrix_quadratic_forms_3) (zero : factorial_projection_bound)
    (restrict : dimension_reduction_via_projection) {r B : ℕ → ℕ} (dense : ∀ t, r t ≠ 0 ∧ Even (r t) ∧
      ∀ g k (X : shimura_data_matrix_quadratic_forms g k ⊤), g + k ≤ t → X.vanishing_on_fixed_points (r t) → X.greedy_fix.encard ≤ B t) :
    ∃ t : ℕ → ℕ → ℕ, (Computable r ∧ Computable B → Computable₂ t) ∧ ∀ g d, bounded_torsion_points_matrix_quadratic_forms_2 g d (t g d) := by
  obtain ⟨D, hD, start⟩ := start
  obtain ⟨H, hH, zero⟩ := zero
  obtain ⟨T, hT, bound⟩ : ∃ T : ℕ → ℕ, (Computable r ∧ Computable B → Computable T) ∧
      ∀ G g (X : shimura_data_matrix_quadratic_forms g 1 ⊤), g ≤ G → X.greedy_fix.encard ≤ T G := by
    refine ⟨_, fun hc => iterate_step_computable (c := fun t => (H (t + r t)).factorial)
      (prime_ideal_containment_set.computable_factorial_computable_function_closure_5 (hH.comp (prime_ideal_containment_set.add .id hc.1))) hc.2, fun G g X hg => ?_⟩
    refine le_trans (by simp) (encard_iterate_lower_bound restrict (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => ?_)
      G (G + 1) 1 X hg (by omega))
    exact (em _).imp ((dense t).2.2 g k X ht) (zero g k _ _ _ X (by omega) (dense t).1 (dense t).2.1)
  refine ⟨fun g d => T (8 * g * D (g + d)), fun hc => (hT hc).comp
    (prime_ideal_containment_set.mul (prime_ideal_containment_set.mul (.const 8) .fst) (hD.comp (prime_ideal_containment_set.add .fst .snd))), fun g d K _ A hK hA => ?_⟩
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := start (g + d) K A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := induced _ Γ X i₀
  have k := hX.trans (hY.trans (bound (8 * g * D (g + d)) _ Y (by gcongr)))
  exact ⟨(fin_add_order_torsor_encard_le A).trans k, k⟩

theorem main_result_matrix_quadratic_forms_6 (start : bounded_fixed_points_existence_matrix_quadratic_forms_3) (induced : fixed_points_monotone_in_index_matrix_quadratic_forms_3) (zero : factorial_projection_bound)
    (restrict : dimension_reduction_via_projection) (dense : computable_fixed_point_bound) : effective_torsion_bound_conjecture_matrix_quadratic_forms_3 := by
  refine ⟨fun ⟨e, C, h⟩ g d => ?_, fun ⟨e, C, he, hC, h⟩ => ?_⟩ <;> obtain ⟨r, B, hc, dense⟩ := dense e C h <;>
    obtain ⟨t, ht, k⟩ := main_density_existence start induced zero restrict dense
  exacts [⟨_, k g d⟩, ⟨t, ht (hc he hC), k⟩]

end matrix_quadratic_forms_2
