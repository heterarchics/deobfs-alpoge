import Proofs.property_transfer_ring_hom

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition MvPolynomial
open Lie (is_good_transform)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over renaming_disjoint_prop)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]

theorem c_vertex_element (h : p_adic_complete_regular p O) (k : (project_onto_lie_g p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ i u, IsUnit u ∧ a = p ^ i * u := by
  classical
  have e : ∃ i, ¬ (p : O) ^ (i + 1) ∣ a := not_forall.1 fun u => n (krull_intersection_zero h fun i => (pow_dvd_pow _ i.le_succ).trans (u i))
  obtain ⟨u, r⟩ : (p : O) ^ Nat.find e ∣ a := by
    cases z : Nat.find e with
    | zero => simp
    | succ i => exact not_not.1 (Nat.find_min e (z ▸ i.lt_succ_self))
  exact ⟨_, u, is_unit_of_not_dvd_maximal h k fun ⟨c, q⟩ => Nat.find_spec e ⟨c, r.trans (by rw [q]; ring)⟩, r⟩
theorem affine_set (h : p_adic_complete_regular p O) (k : (project_onto_lie_g p O).IsMaximal) : IsDomain O :=
  have : Nontrivial O := ⟨0, 1, fun u => k.ne_top ((Ideal.eq_top_iff_one _).2 (u ▸ zero_mem _))⟩
  have : NoZeroDivisors O := ⟨fun {a b} u => or_iff_not_imp_left.2 fun n => by
    obtain ⟨i, c, v, rfl⟩ := c_vertex_element h k n
    exact ((h.1.pow i).mul v.isRegular).1 (u.trans (mul_zero _).symm)⟩
  NoZeroDivisors.to_isDomain O
theorem coprime_to_p_is_unit (h : IsAdicComplete (project_onto_lie_g p A) A) {n : ℕ} (c : n.Coprime p) : IsUnit (n : A) := by
  obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom A)
  exact isUnit_of_mul_isUnit_right (isUnit_of_isUnit_mod_p_pow h isUnit_one (b := r * n) ⟨-s, by simp only [eq_intCast, Int.cast_natCast] at t; linear_combination t⟩)
abbrev epsilon_M (t : Fin m → R) : MvPolynomial (Fin m) ℤ →+* R := eval₂Hom (Int.castRingHom R) t
theorem eval_hom_compat {t : Fin m → R} {t' : Fin m → B} {x : R →+* A} {y : B →+* A} (h : ∀ i, x (t i) = y (t' i)) : x.comp (epsilon_M t) = y.comp (epsilon_M t') :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simpa using h i
theorem int_valuation (quarter_min : theta_functoriality) (w : growth_condition_siegel_parabolic_covering p W) (h : p_adic_complete_regular p R) {t : Fin m → R} (etale_and_subring : induces_etale_map_mod_p p (epsilon_M t)) : ∃ (U : presentation_data_pade_approximation_main p W m) (x : R →+* U.S),
    (∀ i, x (t i) = U.t i) ∧ ∀ (A : Type) [CommRing A] (j : W →+* A) (ξ : R →+* A), IsAdicComplete (project_onto_lie_g p A) A →
      ∃ y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j := by
  have := affine_set w.2.1 w.2.2.1
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := quarter_min p _ R (MvPolynomial (Fin m) W) _ w.1 h etale_and_subring (epsilon_M X) (IsRegular.of_ne_zero (by
    rw [← map_natCast C, Ne, C_eq_zero]; exact w.2.1.1.ne_zero))
  refine ⟨⟨B, i.comp C, fun l => i (X l), h1, (show i = eval₂Hom (i.comp C) fun l => i (X l) from
    ringHom_ext (by simp) (by simp)) ▸ h2⟩, y,
    fun l => by simpa using DFunLike.congr_fun h3 (X l), fun A _ j ξ c => ?_⟩
  obtain ⟨z, ⟨a, b⟩, -⟩ := h4 A (eval₂Hom j (ξ ∘ t)) ξ c (eval_hom_compat (by simp))
  exact ⟨z, b, RingHom.ext fun r => (DFunLike.congr_fun a _).trans (eval₂Hom_C _ _ r)⟩
theorem divisibility_transfer_via_lift (el : formal_etale_algebraic_uniqueness) (term_soudpy : etale_standard_property) (cl : auxiliary_condition_c) (w : growth_condition_siegel_parabolic_covering p W) (h : p_adic_complete_regular p R) {t : Fin m → R} (etale_and_subring : induces_etale_map_mod_p p (epsilon_M t)) {U : presentation_data_pade_approximation_main p W m} {x : R →+* U.S}
    (block_embed : ∀ i, x (t i) = U.t i) (o : p_adic_complete_regular p O) (k : (project_onto_lie_g p O).IsMaximal) (y : U.S →+* O) (v : κ' → O) (𝒪 : Set ((R →+* W) × (κ' → W))) (i : ℕ)
    (H : ∀ f : MvPolynomial (R ⊕ κ') W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ f.eval₂ (.id W) (Sum.elim o.1 o.2)) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ' U.S)
    (hF : ∀ o ∈ 𝒪, ∀ z ∈ U.poly_degree_bound_structure, z.comp x = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := id etale_and_subring
  obtain ⟨n, a, b, e1, e2⟩ := term_soudpy _ _ f f1
  choose s hs using mk_surjective (I := project_onto_lie_g p R)
  have ev : ∀ (T : Type) [CommRing T] (z : U.S →+* T) (ξ : R → T) (u : κ' → T),
      ((∑ l, C (x (s (a l))) * X (.inl (s (b l)))) ^ i * rename Sum.inr F).eval₂ z (Sum.elim ξ u) =
        (∑ l, z (x (s (a l))) * ξ (s (b l))) ^ i * F.eval₂ z u := fun T _ z ξ u => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ') O y (Sum.elim (y.comp x) v) ((fun o => (o.1 ∘ t, Sum.elim o.1 o.2)) '' 𝒪) i k (fun g u => by
    have := H (rename (Sum.elim (Sum.inl ∘ t) id) g) fun o q => (u _ ⟨o, q, rfl⟩).trans (dvd_of_eq (by
      rw [eval₂_rename]; exact congrArg (g.eval₂ _) (funext (by rintro (_ | _) <;> rfl))))
    rw [eval₂_rename] at this
    exact this.trans (dvd_of_eq (congrArg (g.eval₂ _) (funext (by rintro (l | _); exacts [congrArg y (block_embed l), rfl]))))) _ (by
    rintro _ ⟨⟨ξ, u⟩, q, rfl⟩ z r c
    refine Dvd.dvd.trans ?_ (ev W z ξ u).symm.dvd
    by_cases d : (p : W) ∣ ∑ l, z (x (s (a l))) * ξ (s (b l))
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    have c' : (z.comp x).comp (epsilon_M t) = ξ.comp (epsilon_M t) := eval_hom_compat fun l => (congrArg z (block_embed l)).trans (congrFun c l)
    have g : ∀ (ξ : R →+* W) r, Ideal.quotientMap _ ξ (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one ξ) r = mk (project_onto_lie_g p W) (ξ (s r)) := fun ξ r => by
      rw [← Ideal.quotientMap_mk (H := almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one ξ), hs]
    refine (hF _ q z r ((el p _ R W _ w.1 h etale_and_subring _ w.2.1.2 (Ideal.mem_span_singleton_self _) _ ((mk _).comp ξ) rfl).unique
      ⟨RingHom.ext fun r => ?_, c'⟩ ⟨rfl, rfl⟩)).mul_left _
    have := e2 _ (Ideal.quotientMap _ _ (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one (z.comp x))) (Ideal.quotientMap _ ξ (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one ξ))
      (Ideal.Quotient.ringHom_ext (by
        rw [RingHom.comp_assoc, RingHom.comp_assoc _ f, f2]
        exact congrArg (mk _).comp c')) (mk _ r)
    simp only [g _ (a _), g _ (b _), ← map_mul, ← map_sum] at this
    exact sub_eq_zero.1 (((is_unit_of_not_dvd_maximal w.2.1 w.2.2.1 d).map (mk _)).mul_right_eq_zero.1 this))
  rw [ev] at this
  refine (IsUnit.pow i (isUnit_of_isUnit_mod_p_pow o.2 isUnit_one ?_)).dvd_mul_left.1 this
  simpa using map_dvd_2 (y.comp x) (a := ∑ l, s (a l) * s (b l) - 1) (mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simpa [hs] using e1)))

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L N M : ℕ} {κ : sq_matrix D.n (contraction_like_map p)}
theorem top_A (a : partition_data e L) : induces_etale_map_mod_p p (epsilon_M a.t) := by
  obtain ⟨f, f1, f2⟩ := a.etale_and_subring
  have k : RingHom.ker (map (σ := Fin e.s.m) (Int.castRingHom (ZMod p))) = project_onto_lie_g p _ := by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨f.comp (Ideal.Quotient.lift _ _ fun _ h => k.ge h), RingHom.Etale.stableUnderComposition _ f (.of_bijective
    ⟨RingHom.lift_injective_of_ker_le_ideal _ _ k.le, Ideal.Quotient.lift_surjective_of_surjective _ _
      (map_surjective _ (ZMod.ringHom_surjective _))⟩) f1, ringHom_ext' (RingHom.ext_int _ _) fun i =>
        (congrArg f (map_X _ i)).trans ((f2 i).trans (congrArg _ (eval₂Hom_X' _ _ i).symm))⟩
theorem p_pow_div_val_induction_step {E₀} {a a' : partition_data e (3 * M)} (r : triangular_group_structure e E₀) (c : M.Coprime p) (h : a ∈ e.𝒜 _) (h' : a' ∈ e.𝒜 _) {j : e.W →+* A} {x x' Γ}
    (P : pairing_with_nu_definition e N a a' κ j x x' Γ) (i : ℕ) (f) (k : ∀ α y ξ index_map_2 Γ', weight_lattice_closure e N α y → principal_element_conditions e N a a' κ α y (e.ι.comp ξ) (e.ι.comp index_map_2) (Γ'.map e.ι) →
      (p : e.W) ^ i ∣ val e a a' (.id _) ξ index_map_2 Γ' f) : (p : A) ^ i ∣ val e a a' j x x' Γ f := P i f fun α y _ _ _ o t => by
  obtain ⟨-, ξ, index_map_2, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := double_coset_image r c h h' o t
  exact (computable_pred_nat_dvd e.ι (k α y _ _ _ o t)).trans (valuation_commutes_with_ring_hom _ _ _ _ _ f).dvd
theorem congruence_transfer_under_global_hypotheses (w : loc_global_hypotheses) (el : formal_etale_algebraic_uniqueness) (term_soudpy : etale_standard_property) (cl : auxiliary_condition_c) (quarter_min : theta_functoriality) (scaling_factor_existence : group_assignment_family) (etale_and_subring : over_implies_property) (up : base_axioms) : congruence_transfer_property :=
  Q_from_P_via_transfer scaling_factor_existence <| Q_from_P_via_transfer etale_and_subring <| Q_from_P_via_transfer up <| Q_holds_for_large_primes fun D 𝒞 p _ e _ h3 _ up _ etale_and_subring _ ⟨E₀, scaling_factor_existence⟩ M countable_mv_polynomial a m O _ j φ ⟨o, _, _, k⟩ N a' m' c map_ofReal_formula η g κ x _ x' Γ matrix_compatibility_under_map _ _ _ P i f h => by
  obtain ⟨U, x₀, t₀, u⟩ := int_valuation quarter_min (option_degree_weight w e.toLoc) ⟨a'.list_to_fin_function, a'.exists_compl_x⟩ (top_A a')
  obtain ⟨y₀, one_le_y_x, rfl⟩ := u O j (x'.comp η) o.2
  obtain ⟨B, _, ι, ζ, h1, h2, h4, h5⟩ := quarter_min p _ _ U.S η hasDerivAt_product_scaled ⟨c.list_to_fin_function, c.exists_compl_x⟩ (etale_and_subring M countable_mv_polynomial c map_ofReal_formula M countable_mv_polynomial a' m' η g 1 base_case_property_pade_approximation_main matrix_compatibility_under_map) x₀ U.pad.1
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := h5 O y₀ x' o.2 one_le_y_x.symm
  have ev : ∀ (T : Type) [CommRing T] (z : B →+* T) (ξ : a.R →+* T) (Δ : sq_matrix e.s.N T), (f.eval₂ (C.comp (ι.comp U.j)) (Sum.elim (X ∘ Sum.inl)
      (Sum.elim (C.comp ζ) fun l => (g⁻¹.1.map (C.comp ζ) * of fun r s => X (Sum.inr (r, s)) :
        sq_matrix e.s.N (MvPolynomial (a.R ⊕ Fin e.s.N × Fin e.s.N) B)) l.1 l.2))).eval₂ z (Sum.elim ξ fun l => Δ l.1 l.2) =
      val e a c (z.comp (ι.comp U.j)) ξ (z.comp ζ) (g⁻¹.1.map (z.comp ζ) * Δ) f := fun T _ z ξ Δ =>
    (hom_eval₂ f _ (eval₂Hom z _) _).trans (congrArg₂ f.eval₂ (RingHom.ext fun _ => eval₂Hom_C _ _ _) (funext (by
      rintro (_ | _ | _) <;> simp [Matrix.mul_apply])))
  have inv_apply_2 : ∀ (T : Type) [CommRing T] (z : c.R →+* T) (s : GL (Fin e.s.N) c.R) (Δ : sq_matrix e.s.N T), s⁻¹.1.map z * (s.1.map z * Δ) = Δ :=
    fun T _ z s Δ => by rw [← mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero z) (map_one z), one_mul]
  have := divisibility_transfer_via_lift el term_soudpy cl (option_degree_weight w e.toLoc) ⟨a'.list_to_fin_function, a'.exists_compl_x⟩ (top_A a') (U := U.up ι h1 h2) (x := ζ.comp η)
    (fun l => (DFunLike.congr_fun h4 _).trans (congrArg ι (t₀ l))) o k y (Sum.elim x fun l : Fin e.s.N × Fin e.s.N => (g.1.map (y.comp ζ) * Γ) l.1 l.2)
    {s | ∃ α r, ∃ (ξ : a.R →+* e.W) (Δ : sq_matrix e.s.N e.W), s.2 = Sum.elim ξ (fun l : Fin e.s.N × Fin e.s.N => Δ l.1 l.2) ∧ weight_lattice_closure e N α r ∧
      principal_element_conditions e N a a' κ α r (e.ι.comp ξ) (e.ι.comp s.1) (Δ.map e.ι)} i (fun F q => by
      have := p_pow_div_val_induction_step scaling_factor_existence countable_mv_polynomial m m' P i (rename (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)) F) fun α r ξ index_map_2 Δ s t =>
        (q (index_map_2, _) ⟨α, r, ξ, Δ, rfl, s, t⟩).trans (dvd_of_eq (by
          rw [val, eval₂_rename]; exact congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))
      rw [val, eval₂_rename] at this
      exact this.trans (dvd_of_eq (congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))) _ (by
      rintro ⟨index_map_2, _⟩ ⟨α, r, ξ, Δ, rfl, s, t⟩ z q (rfl : _ = index_map_2)
      refine Dvd.dvd.trans (divisibility_reflects_along_inclusion e.toLoc ?_) (ev _ z ξ Δ).symm.dvd
      obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c map_ofReal_formula η g (e.ι.comp (z.comp ζ)) _ _ matrix_compatibility_under_map t.2.1
      rw [map_pow, map_natCast, valuation_commutes_with_ring_hom, show z.comp (ι.comp U.j) = _ from q]
      refine h α r _ _ _ s (compose_over_data h3 (dvd_mul_right _ _) matrix_compatibility_under_map n ?_)
      rwa [← inv_apply_2 _ (z.comp ζ) g⁻¹ Δ, Matrix.map_mul] at t)
  rwa [ev, inv_apply_2] at this

def property_val_divisibility : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => uniform_over_coprime e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  p_adic_complete_regular p O → (project_onto_lie_g p O).IsMaximal → pairing_with_nu_definition e N a a' κ j x x' Γ → e7_structure e a j x
theorem main_inductive_hypothesis_established (w : loc_global_hypotheses) (el : formal_etale_algebraic_uniqueness) (term_soudpy : etale_standard_property) (cl : auxiliary_condition_c) (quarter_min : theta_functoriality) (twisted_eval_hom : p_henselian_ring_conditions) (scaling_factor_existence : group_assignment_family) (nb : m_def_7) : property_val_divisibility :=
  Q_from_P_via_transfer scaling_factor_existence <| Q_from_P_via_transfer nb <| Q_holds_for_large_primes fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, scaling_factor_existence⟩ M countable_mv_polynomial a m a' m' N κ O _ j x x' Γ o k P => by
  obtain ⟨U, x₀, t₀, u⟩ := int_valuation quarter_min (option_degree_weight w e.toLoc) ⟨a.list_to_fin_function, a.exists_compl_x⟩ (top_A a)
  obtain ⟨y₀, rfl, rfl⟩ := u O j x o.2
  obtain ⟨V, π, y, h1, h2, rfl⟩ := swap_sum_components (option_degree_weight w e.toLoc) twisted_eval_hom o.2 k.isPrime y₀
  rw [h1.pair_element] at P ⊢
  by_contra n
  refine k.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  simpa using divisibility_transfer_via_lift el term_soudpy cl (option_degree_weight w e.toLoc) ⟨a.list_to_fin_function, a.exists_compl_x⟩ (top_A a) (x := π.comp x₀) (fun l => (congrArg π (t₀ l)).trans (h1.2 l)) o k y _
    {s | ∃ r E, a.is_pull_family (e.ι.comp s.1) r E} 1 (fun F q => p_pow_div_val_induction_step scaling_factor_existence countable_mv_polynomial m m' P 1 F fun α r ξ index_map_2 Δ _ ⟨_, _, E, _, t, _⟩ => q (ξ, _) ⟨r, E, t⟩) 1
    fun s ⟨r, E, t⟩ z q v => (n ⟨_, r, E, t, fun c d => by
      obtain ⟨b, hb⟩ := ((nb M countable_mv_polynomial a m).1 c d).2 V.S V.j (π.comp x₀) V.pad h2
      exact ⟨b, congrArg e.ι ((DFunLike.congr_fun q b).symm.trans ((congrArg z hb).trans (DFunLike.congr_fun v c))),
        (congrArg y hb).symm⟩⟩).elim
def property_lift_existence : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => uniform_over_coprime e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, compatible_lift_data p φ φ (RingHom.id O) →
  e7_structure e a j x → lift_compatibility_condition e a φ x G → IsUnit (restricted_submatrix_determinant e.H e.μ G) → ∃ (J : p_ring e) (φ₀ : _) (I : iterated_lift_data a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), matrix_degree_bounded.Lift a φ₀ ∧ sc_reaches_class a J I.x ∧ compatible_lift_data p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem toj (w : loc_global_hypotheses) (twisted_eval_hom : p_henselian_ring_conditions) (g_inverse_lipschitz : p_henselian_dual_basis) (un : valuation_power_of_prime) (nb : m_def_7) (hf : lift_unit_preservation_property) : property_lift_existence :=
  Q_from_P_via_transfer nb <| Q_from_P_via_transfer hf <| Q_holds_for_large_primes fun D 𝒞 p _ e _ h3 _ hf _ nb M countable_mv_polynomial a m O _ j φ x G k o P F u => by
  obtain ⟨-, ⟨U, x₀, n₀, q⟩, nb⟩ := nb M countable_mv_polynomial a m
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := q O j x o.1.2 P
  obtain ⟨φ₀, l, -⟩ := id F
  obtain ⟨V, π, h1, h2, -, -, h5⟩ := (twisted_eval_hom p _ _ U (option_degree_weight w e.toLoc)).2.2.2.2.1 (restricted_submatrix_determinant e.H e.μ ((e.Φ a φ₀).map x₀))
  obtain ⟨v, rfl, -⟩ := h5 O y o.1.2 (map_commutes_with_special_element y ▸ hf _ a m O φ _ G φ₀ o.1 o.2.2.1 l F u)
  obtain ⟨J, I, π', ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩, -⟩ := (nb V _ (n₀.pull h1)).2.2 φ₀ k l (h2.imp fun _ u => u.trans (map_commutes_with_special_element π).symm)
  let := π'.toAlgebra
  have : Module.Finite V.S J.S := sum_bounded_by_next_growth
  have := o.2.1.isPrime
  obtain ⟨Q, -, q_bracket_bound, pm_identity⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((project_onto_lie_g p O).comap v) (⊥ : Ideal J.S) fun r h =>
    mem_span_singleton.2 (map_dvd_2 v (opaque_implication_3 r ⟨0, (show π' r = 0 from h).trans (mul_zero _).symm⟩))
  obtain ⟨T, _, ψ, i, z, r1, r2, -⟩ := un.1 p _ _ O π' hasDerivAt_product_scaled J.pad ((g_inverse_lipschitz p _ _ V (option_degree_weight w e.toLoc)).1 _ _ t1) φ v Q o q_bracket_bound pm_identity
  exact ⟨J, φ₀, I, T, _, ψ, i, z, l, t2 ▸ (n₀.pull h1).pull t1, r1, by rw [t2, ← RingHom.comp_assoc _ π', r2]; rfl,
    by rw [h1.pair_element, ← t1.pair_element, r2]; rfl⟩

end almost_complex_lattice_automorphic.pade_approximation_main
