import Proofs.flat_ideal_valuation_transfer

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.D.holomorphic_approximation
open MvPolynomial
variable {N n d a b : ℕ} {K : Type} [Field K]

theorem homogeneous_component_mul_of_homogeneous {G : exponential_map_posdef N K} (h : G.IsHomogeneous d) (n : ℕ) (q : exponential_map_posdef N K) :
    homogeneousComponent (n + d) (q * G) = homogeneousComponent n q * G := by
  induction q using MvPolynomial.induction_on' with
  | monomial s a =>
    have m := isHomogeneous_monomial (d := s) a rfl
    rw [homogeneousComponent_of_mem (m.mul h), homogeneousComponent_of_mem m]
    simp only [add_left_inj, ite_mul, zero_mul]
  | add p q a b => rw [add_mul, map_add, map_add, a, b, add_mul]

theorem fin_disjoint_extension (h : n + 1 ≤ N) (κ : Fin (N - (n + 1)) → Fin N) : ∃ μ : Fin (n + 1) → Fin N, μ.Injective ∧ ∀ i, μ i ∉ Set.range κ := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (n + 1) ↪ {i // ¬ i ∈ Set.range κ}) := Function.Embedding.nonempty_of_card_le (by
    have := Fintype.card_range_le κ
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_fin] at this ⊢
    refine Nat.le_sub_of_add_le ((Nat.add_le_add_left (le_trans (le_of_eq ?_) this) _).trans (by omega))
    exact Fintype.card_congr (Equiv.refl _))
  exact ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => (e i).2⟩

section
variable {O : ValuationSubring K} {I : Ideal (exponential_map_posdef N K)} {P : Ideal (exponential_map_posdef N O)} {E : ℕ} (p0 : P.IsPrime) (h_ideal_le_bound : I.comap (map O.subtype) ≤ P)
  (pm : ∀ c : O, O.valuation c < 1 → C c ∈ P) (bound_card_product_function_space : ∀ (f : exponential_map_posdef N K) (m : ℕ), E ≤ m → f.IsHomogeneous m → f ∉ I →
    ∃ (c : K) (f₀ : exponential_map_posdef N O), f₀.IsHomogeneous m ∧ f₀ ∉ P ∧ f - C c * map O.subtype f₀ ∈ I)
include p0 h_ideal_le_bound pm bound_card_product_function_space

theorem map_gl_mul_inv (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) {t u : exponential_map_posdef N O} {T M : ℕ} (ht : t.IsHomogeneous T)
    (hu : u.IsHomogeneous M) (h_gaussian_step : u ∉ P) (h : map O.subtype t ∈ I ⊔ Ideal.span {map O.subtype u}) (l : Fin N) :
    ∃ v, X l ^ (E + M) * t - v * u ∈ I.comap (map O.subtype) := by
  obtain ⟨j, h_mem_sup_left, _, hw, s⟩ := Submodule.mem_sup.1 h
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  have k := hI _ (I.mul_mem_left (X l ^ (E + M)) h_mem_sup_left) (E + T + M)
  rw [eq_sub_of_add_eq s, mul_sub, ← mul_assoc, map_sub, homogeneous_component_mul_of_homogeneous (hu.map _),
    homogeneousComponent_of_mem ((isHomogeneous_X_pow l (E + M)).mul (ht.map _)), ite_eq_left (by omega)] at k
  have ratio_le_sum_cross := homogeneousComponent_isHomogeneous (E + T) (X l ^ (E + M) * w)
  generalize homogeneousComponent (E + T) (X l ^ (E + M) * w) = v at k ratio_le_sum_cross
  simp only [Ideal.mem_comap, map_sub, map_mul, map_pow, map_X]
  by_cases vanishing_ideal_derivation_vanishing_ideal : v ∈ I
  · exact ⟨0, by simpa using I.add_mem k (I.mul_mem_right (map O.subtype u) vanishing_ideal_derivation_vanishing_ideal)⟩
  obtain ⟨c, v₀, -, v1, v2⟩ := bound_card_product_function_space v _ le_self_add ratio_le_sum_cross vanishing_ideal_derivation_vanishing_ideal
  have k := I.add_mem k (I.mul_mem_right (map O.subtype u) v2)
  rw [sub_mul, sub_add_sub_cancel] at k
  by_cases c_in_o : c ∈ O
  · exact ⟨C ⟨c, c_in_o⟩ * v₀, by rwa [map_mul, map_C]⟩
  have c1 : O.valuation c⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge fun q => c_in_o ((O.valuation_le_one_iff c).1 q))
  have c2 : C c⁻¹ * C c = (1 : exponential_map_posdef N K) := by rw [← C_mul, inv_mul_cancel₀ fun z : c = 0 => c_in_o (z ▸ O.zero_mem), C_1]
  lift c⁻¹ to O using (O.valuation_le_one_iff _).1 c1.le with c'
  have := P.sub_mem (P.mul_mem_right (X l ^ (E + M) * t) (pm c' c1)) (h_ideal_le_bound (show C c' * (X l ^ (E + M) * t) - v₀ * u ∈ _ by
    simp only [Ideal.mem_comap, map_sub, map_mul, map_pow, map_X, map_C, O.subtype_apply]
    convert I.mul_mem_left (C (c' : K)) k using 1
    linear_combination (map O.subtype v₀ * map O.subtype u) * c2))
  rw [sub_sub_cancel] at this
  exact ((p0.mem_or_mem this).elim v1 h_gaussian_step).elim

theorem index_type_constructor (pointwise_subset_of_family_eq : saturation_axioms) (gb : graded_system_axioms) (cr : cramer_rule_determinant) (ci : characterization_ideal_saturation_main_theorems) (cl : integral_span) (m : entropy_axioms_full n d a b I)
    (pr : I.IsPrime ∧ saturation_2 I = I ∧ ∀ l, X l ∉ I) (ideal_comap_inl : ∀ l, X l ∉ P) {q : ℕ} (G : Fin q → exponential_map_posdef N O) (hG : ∀ j, (G j).IsHomogeneous d)
    (nN : n + 1 ≤ N) (sc_from_growth : saturation_2 (gen G) = I.comap (map O.subtype)) (rk : frobenius_energy_measure (N - (n + 1)) G)
    (fourier_coefficient : ∀ (k : Type) [Field k] (φ : O →+* k), strong_effective_nullstellensatz_c (N - (n + 1)) (span_2 φ G))
    (multiplication_is_invariant : ∀ (k : Type) [Field k] (φ : O →+* k) e (γ : atom_collection N n a O) (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S',
      map φ (rel e γ (G ∘ ι) κ μ l l' S S') = rel e (fun l S => map φ (γ l S)) (span_2 φ G ∘ ι) κ μ l l' S S')
    (sp : ∀ (k : Type) [Field k] (φ : O →+* k) (x : Fin N → k), x ≠ 0 → ∃ (k' : Type) (_ : Field k') (φ' : O →+* k') (x' : Fin N → k'),
      x' ≠ 0 ∧ (is_pull_family (I.comap (map O.subtype)) φ' x' → is_pull_family P φ' x') ∧ ∀ (f : exponential_map_posdef N O) (m : ℕ), f.IsHomogeneous m → eval₂ φ x f = 0 →
        eval₂ φ' x' f = 0) : ∃ e γ, exists_good_kahler_form n a b e (I.comap (map O.subtype)) γ := by
  classical
  have can := fun hI t u T M => map_gl_mul_inv p0 h_ideal_le_bound pm bound_card_product_function_space hI (t := t) (u := u) (T := T) (M := M)
  generalize left_kernel_of_one_minus_eps : I.comap (map O.subtype) = J at sc_from_growth sp h_ideal_le_bound can ⊢
  replace left_kernel_of_one_minus_eps := left_kernel_of_one_minus_eps.symm
  obtain ⟨morphism_lift_with_section, h_proj_onto_lie, h_lie_g_prop⟩ := pr
  obtain ⟨e₀, γ₀, c1⟩ := m.canonical
  have mem_span_singleton_iff_dvd : J.map (map O.subtype) = I := left_kernel_of_one_minus_eps ▸ (cl N K K O O (RingHom.id _) I fun _ => rfl).1
  have extend_scalars_submodule_theta_series_lie_algebra : saturation_2 (gen (span_2 O.subtype G)) = I := by
    rw [((gb N O _ G).2.2.2 K O.subtype).1]
    refine le_antisymm (((pointwise_subset_of_family_eq N K _).2.2.1 I ((Ideal.map_mono ((pointwise_subset_of_family_eq N O _).1.trans sc_from_growth.le)).trans mem_span_singleton_iff_dvd.le)).trans h_proj_onto_lie.le) ?_
    rw [← mem_span_singleton_iff_dvd, ← sc_from_growth]
    exact ((pointwise_subset_of_family_eq N O _).2.2.2.2.2.2 K O.subtype).1
  have pt := (ci N n a b e₀ K _ _ _ (fourier_coefficient K O.subtype) nN c1.1).1 (((pointwise_subset_of_family_eq N K _).2.2.2.2.2.1 n a b e₀ _).1 (extend_scalars_submodule_theta_series_lie_algebra ▸ c1))
  have r1 : ∀ (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S', rel e₀ γ₀ (span_2 O.subtype G ∘ ι) κ μ l l' S S' ∈ I := fun ι κ μ l l' S S' => by
    obtain ⟨r, h⟩ := (pointwise_subset_of_family_eq N K (gen (span_2 O.subtype G))).2.2.2.2.1 _ (fun k _ φ x o => (pt k φ x o).2 ι κ μ l l' S S') l
    exact (morphism_lift_with_section.mem_or_mem (morphism_lift_with_section.mem_of_pow_mem r (((pointwise_subset_of_family_eq N K _).1.trans extend_scalars_submodule_theta_series_lie_algebra.le) h))).resolve_left (h_lie_g_prop l)
  have det_nonzero_adjoin : ∀ (k : Type) [Field k] (ψ : K →+* k) x, is_pull_family I ψ x → ∃ l S, x l ≠ 0 ∧ eval₂ ψ x (γ₀ l S) ≠ 0 := fun k _ ψ x is_pull_family_3 => by
    obtain ⟨l', S, ne⟩ := (pt k ψ x (((pointwise_subset_of_family_eq N K _).2.2.2.1 k ψ x).1.1 (extend_scalars_submodule_theta_series_lie_algebra ▸ is_pull_family_3))).1
    obtain ⟨w, c, -, -, c0, v⟩ := c1.2 k ψ x is_pull_family_3.1 is_pull_family_3.2
    obtain ⟨l, xl⟩ := Function.ne_iff.1 is_pull_family_3.1
    rw [v] at ne
    exact ⟨l, S, xl, (v l S).trans_ne (mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ xl)) (right_ne_zero_of_mul ne))⟩
  have ex : (Finset.univ.filter fun p : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ₀ p.1 p.2 ∉ I).Nonempty := by_contra fun no => by
    obtain ⟨r, h⟩ := (pointwise_subset_of_family_eq N K I).2.2.2.2.1 1 (fun k _ φ x o => by_contra fun _ => by
      obtain ⟨l, S, -, ne⟩ := det_nonzero_adjoin k φ x o
      exact no ⟨(l, S), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z => ne (o.2 _ z)⟩⟩) ⟨0, by omega⟩
    exact h_lie_g_prop _ (mul_one (X _ : exponential_map_posdef N K) ▸ morphism_lift_with_section.mem_of_pow_mem r h)
  have neg_I_squared : ∀ l f, f ∉ I → X l ^ E * f ∉ I := fun l f h z => (morphism_lift_with_section.mem_or_mem z).elim (fun z => h_lie_g_prop l (morphism_lift_with_section.mem_of_pow_mem _ z)) h
  choose! c f₀ f1 f2 pair_three_eq_not using fun (p : Fin N × (Fin a → Fin (n + 1) → Fin N)) h =>
    bound_card_product_function_space _ _ le_self_add ((isHomogeneous_X_pow p.1 E).mul (c1.1 p.1 p.2)) (neg_I_squared p.1 _ h)
  obtain ⟨p₀, m₀, extended_model⟩ := Finset.exists_max_image _ (fun p => O.valuation (c p)) ex
  replace m₀ := (Finset.mem_filter.1 m₀).2
  have c0 : c p₀ ≠ 0 := fun z => neg_I_squared p₀.1 _ m₀ (by simpa [z] using pair_three_eq_not p₀ m₀)
  have mk : ∀ l S, ∃ g : exponential_map_posdef N O, g.IsHomogeneous (E + e₀ + a * (n + 1) + b) ∧ X l ^ E * γ₀ l S - C (c p₀) * map O.subtype g ∈ I ∧
      ((l, S) = p₀ → g ∉ P) := fun l S => by
    by_cases h : γ₀ l S ∈ I
    · exact ⟨0, isHomogeneous_zero _ _ _, by rw [map_zero, mul_zero, sub_zero]; exact I.mul_mem_left _ h, fun z => (m₀ (z ▸ h)).elim⟩
    obtain ⟨t, cylinder_indicator⟩ := (O.valuation_le_iff _ _).1 (extended_model (l, S) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    refine ⟨C t * f₀ (l, S), ?_, ?_, fun z k => ?_⟩
    · simpa only [add_assoc] using (f1 (l, S) h).C_mul t
    · rw [map_mul, map_C, ← mul_assoc, ← C_mul, mul_comm (c p₀), O.subtype_apply, cylinder_indicator]
      exact pair_three_eq_not (l, S) h
    · rw [z] at cylinder_indicator
      rw [show t = 1 from Subtype.ext ((mul_eq_right₀ c0).1 cylinder_indicator), map_one, one_mul] at k
      exact f2 (l, S) h k
  choose γ field_extension_valuation_closure existence_of_t_and_pi ev_negation_identity using mk
  have r2 : ∀ (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S', rel (E + e₀) γ (G ∘ ι) κ μ l l' S S' ∈ J := fun ι κ μ l l' S S' => by
    rw [left_kernel_of_one_minus_eps, Ideal.mem_comap, multiplication_is_invariant, ← I.unit_mul_mem_iff_mem (c0.isUnit.map C)]
    have := r1 ι κ μ l l' S S'
    unfold rel at this ⊢
    generalize ∏ t, (Matrix.of fun i j => extended_jacobian_entry (span_2 O.subtype G ∘ ι) κ (μ i) (X (S' t j))).det = D' at this ⊢
    generalize ∏ t, (Matrix.of fun i j => extended_jacobian_entry (span_2 O.subtype G ∘ ι) κ (μ i) (X (S t j))).det = D at this ⊢
    convert I.add_mem (I.sub_mem (I.mul_mem_left (X l ^ E * X l' ^ E) this) (I.mul_mem_left (X l' ^ (E + e₀) * D') (existence_of_t_and_pi l S)))
      (I.mul_mem_left (X l ^ (E + e₀) * D) (existence_of_t_and_pi l' S')) using 1
    ring
  have g2 : ∀ (k : Type) [Field k] (ψ : K →+* k) x, is_pull_family I ψ x → ∃ l S, eval₂ (ψ.comp O.subtype) x (γ l S) ≠ 0 := fun F _ ψ x o => by
    obtain ⟨l, S, xl, ne⟩ := det_nonzero_adjoin F ψ x o
    refine ⟨l, S, fun z => ?_⟩
    have := o.2 _ (existence_of_t_and_pi l S)
    rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_map, z, mul_zero, sub_zero, eval₂_pow, eval₂_X] at this
    exact mul_ne_zero (pow_ne_zero _ xl) ne this
  have nz : ∀ (k : Type) [Field k] (φ : O →+* k) x, is_pull_family (gen G) φ x → ∃ l S, eval₂ φ x (γ l S) ≠ 0 := fun F _ φ' x' h_coeff_bound_5 => by
    by_contra no
    obtain ⟨F, _, φ, x, x0, h_is_pull_family_5, z⟩ := sp F φ' x' h_coeff_bound_5.1
    replace h_coeff_bound_5 := ((gb N O _ G).1 F φ x).1.2 ⟨x0, fun j => z _ _ (hG j) (h_coeff_bound_5.2 _ (Ideal.subset_span ⟨j, rfl⟩))⟩
    have o : is_pull_family J φ x := sc_from_growth ▸ ((pointwise_subset_of_family_eq N O _).2.2.2.1 F φ x).1.2 h_coeff_bound_5
    replace h_is_pull_family_5 := h_is_pull_family_5 o
    obtain ⟨ι, κ, ne⟩ := rk F φ x h_coeff_bound_5
    obtain ⟨μ, μ1, μ2⟩ := fin_disjoint_extension nN κ
    obtain ⟨l, xl⟩ := Function.ne_iff.1 o.1
    replace xl : x l ≠ 0 := xl
    have real_inequality_convexity : ∀ l' S', ∃ D, X l ^ (E + e₀) * (det_update_col_def G ι κ ^ (n + 1)) ^ a * γ l' S' - D * γ l (fun _ => μ) ∈ J := fun l' S' => ⟨_, by
      have := r2 ι κ μ l' l S' fun _ => μ
      have dg : (Matrix.of fun i j => extended_jacobian_entry (G ∘ ι) κ (μ i) (X (μ j))) = Matrix.diagonal fun _ => det_update_col_def G ι κ := Matrix.ext fun i j => by
        rw [Matrix.of_apply, (cr N _ O _ κ _).2.2.1 _ (μ2 j), Matrix.diagonal_apply]
        exact if_congr (μ1.eq_iff.trans eq_comm) rfl rfl
      unfold rel at this
      rwa [Finset.prod_const, dg, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at this⟩
    have u0 : eval₂ φ x (γ l fun _ => μ) = 0 := z _ _ (field_extension_valuation_closure _ _) (by_contra fun c => no ⟨_, _, c⟩)
    have u1 := field_extension_valuation_closure l fun _ => μ
    generalize γ l (fun _ => μ) = u at real_inequality_convexity u0 u1
    have hu : u ∉ P := fun c => by
      obtain ⟨D, r⟩ := real_inequality_convexity p₀.1 p₀.2
      have := add_mem (h_ideal_le_bound r) (Ideal.mul_mem_left _ D c)
      rw [sub_add_cancel] at this
      exact (p0.mem_or_mem this).elim (fun c => (p0.mem_or_mem c).elim (fun c => ideal_comap_inl l (p0.mem_of_pow_mem _ c))
        fun c => ne (h_is_pull_family_5.2 _ (p0.mem_of_pow_mem _ (p0.mem_of_pow_mem _ c)))) (ev_negation_identity _ _ rfl)
    obtain ⟨r, hr⟩ := (pointwise_subset_of_family_eq N K (I ⊔ Ideal.span {map O.subtype u})).2.2.2.2.1 (map O.subtype (X l * det_update_col_def G ι κ))
      (fun F' _ ψ y o' => by_contra fun c => by
        rw [eval₂_map, eval₂_mul, eval₂_X] at c
        obtain ⟨l', S', ne'⟩ := g2 F' ψ y ⟨o'.1, fun f h => o'.2 f (Ideal.mem_sup_left h)⟩
        obtain ⟨D, r⟩ := real_inequality_convexity l' S'
        have := o'.2 _ (Ideal.mem_sup_left (Ideal.mem_comap.1 (left_kernel_of_one_minus_eps.le r)))
        have primrec_snd_unpair := o'.2 _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        rw [eval₂_map] at this primrec_snd_unpair
        rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_mul, primrec_snd_unpair, mul_zero, sub_zero, eval₂_pow, eval₂_pow, eval₂_pow, eval₂_X] at this
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul c))
          (pow_ne_zero _ (pow_ne_zero _ (right_ne_zero_of_mul c)))) ne' this) l
    obtain ⟨v, t⟩ := can (extend_scalars_submodule_theta_series_lie_algebra ▸ ((gb N K _ _).2.1 _ fun j => (hG j).map O.subtype).2.1) _ u _ _
      (((isHomogeneous_X _ l).mul ((isHomogeneous_X _ l).mul ((gb N O _ G).2.2.1 d _ hG ι κ))).pow r) u1 hu
      (by rwa [map_pow, map_mul, map_X]) l
    have := o.2 _ t
    rw [eval₂_sub, eval₂_mul, eval₂_mul, u0, mul_zero, sub_zero, eval₂_pow, eval₂_pow, eval₂_mul, eval₂_mul, eval₂_X] at this
    exact mul_ne_zero (pow_ne_zero _ xl) (pow_ne_zero _ (mul_ne_zero xl (mul_ne_zero xl ne))) this
  refine ⟨E + e₀, γ, sc_from_growth ▸ ((pointwise_subset_of_family_eq N O _).2.2.2.2.2.1 n a b _ γ).2 ⟨field_extension_valuation_closure, fun k _ φ x x0 h => ?_⟩⟩
  have box_power := ((pointwise_subset_of_family_eq N O (gen G)).2.2.2.2.2.2 k φ).2.1
  rw [← ((gb N O _ G).2.2.2 k φ).1] at box_power
  obtain ⟨w, s, period_matrix_col0, period_matrix_col1, third_moment_residual, fourth_moment_residual⟩ := ((ci N n a b _ k _ _ _ (fourier_coefficient k φ) nN fun l S => (field_extension_valuation_closure l S).map φ).2 fun F _ ψ y o => by
    have o := (box_power F ψ y).1.1 o
    simp only [← multiplication_is_invariant, eval₂_map]
    exact ⟨nz F _ y o, fun ι κ μ l l' S S' => (((pointwise_subset_of_family_eq N O _).2.2.2.1 F _ y).1.2 o).2 _ (sc_from_growth.ge (r2 ι κ μ l l' S S'))⟩).2 k (RingHom.id k) x x0
      ((box_power k (RingHom.id k) x).1.2 ⟨x0, h⟩).2
  exact ⟨w, s, period_matrix_col0, period_matrix_col1.trans ((box_power k (RingHom.id k) x).2 ⟨x0, h⟩), third_moment_residual, fun l S => (eval₂_map φ x (RingHom.id k) _).symm.trans (fourth_moment_residual l S)⟩
end

end ideal_saturation_main_theorems.D.holomorphic_approximation
