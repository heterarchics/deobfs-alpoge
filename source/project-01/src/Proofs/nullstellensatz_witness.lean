import Proofs.effective_nullstellensatz_induction
import Proofs.prime_ideal_generator_lift
set_option autoImplicit false

namespace ideal_saturation_main_theorems.F
open MvPolynomial ideal_saturation_main_theorems.W.ideal_theory_prime
theorem base_hypotheses_to_nullstellensatz_witness : base_hypotheses_structure → strong_effective_nullstellensatz_inductive_step := fun o N n K _ _ O _ I adjugate_times_eval _ sum_is_type_fn st _ h_sum_identity q G e k _ φ x hx => by
  have p2 : ∀ f, truncation_cone_approximation I f → f ∈ I := fun f m => st.le (show f ∈ saturation_2 I from m)
  have p1 : I.IsPrime := by
    obtain ⟨P, h2, h3, -⟩ := sum_is_type_fn.integral K (RingHom.id K)
    rw [show (map (RingHom.id K) : exponential_map_posdef N K →+* exponential_map_posdef N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at h3
    exact (Ideal.ext fun f => (h3 f).trans ⟨p2 f, fun hf => index_type_main.ideal_leq_radical I hf⟩ : P = I) ▸ h2
  obtain ⟨L, _, ψ, ξ, hξ⟩ : ∃ (L : Type) (_ : Field L) (ψ : K →+* L) (ξ : Fin N → L), ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I :=
    ⟨FractionRing (exponential_map_posdef N K ⧸ I), inferInstance, ((algebraMap (exponential_map_posdef N K ⧸ I) _).comp (Ideal.Quotient.mk I)).comp C, (algebraMap (exponential_map_posdef N K ⧸ I) _).comp (Ideal.Quotient.mk I) ∘ X, fun f => by
      rw [← eval₂_comp_left, eval₂_eta, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]⟩
  obtain ⟨H, h, h1, h2, h3⟩ : ∃ (H : Fin (N - (n + 1)) → exponential_map_posdef N K) (h : exponential_map_posdef N K), (∀ t, H t ∈ I) ∧ h ∉ I ∧ ∀ f ∈ I, h * f ∈ gen H := by
    have on : is_pull_family I ψ ξ := ⟨fun h0 => p1.ne_top ((Ideal.eq_top_iff_one _).2 (p2 1 fun l => ⟨1, (hξ _).1 (by simp [h0])⟩)), fun f => (hξ f).2⟩
    obtain ⟨m, H, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    obtain rfl : gen H = I := e
    have fr : ∀ (k : Type) [Field k] (φ : K →+* k) x, is_pull_family (gen H) φ x → (∃ (ι : Fin (N - (n + 1)) → Fin m) (κ : _), eval₂ φ x (det_update_col_def H ι κ) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1) + 1) → Fin m) (κ : _), eval₂ φ x (det_update_col_def H ι κ) = 0 := fun k _ φ x hx => by
      obtain ⟨w, h1, h2⟩ := sum_is_type_fn.smooth k φ x hx.1 hx.2
      exact ((((o.gen N K _ H).1 k φ x).2 hx).2 n w ⟨h1, h2⟩).2
    obtain ⟨ι, κ, h, h1, h2⟩ := o.unit_ratio_nonvanishing N _ K _ H (fun k _ φ x hx => (fr k φ x hx).1) (fun ι κ => index_type_main.ideal_leq_radical _ ((hξ _).1 ((fr L ψ ξ on).2 ι κ))) L ψ ξ on
    exact ⟨H ∘ ι, h, fun t => Ideal.subset_span ⟨ι t, rfl⟩, fun h0 => h2 ((hξ _).2 (Ideal.mul_mem_right _ _ h0)), fun f hf => height_bound_thue_siegel.scalar_times_span_element_in_ideal h1 hf⟩
  have main_composite_result_height_bounds : (gen G).IsPrime := e ▸ Ideal.comap_isPrime _ _
  have mG : ∀ f, f ∈ gen G ↔ map (algebraMap O K) f ∈ I := fun f => e ▸ Iff.rfl
  have h_frame_closure : ∀ j, G j ∈ gen G := fun j => Ideal.subset_span ⟨j, rfl⟩
  rw [← e] at h_sum_identity
  obtain ⟨w, period_matrix_col0, period_matrix_col1⟩ := h_sum_identity k φ x hx.1 hx.2
  obtain ⟨ι, κ, h0⟩ := ((((o.gen N O _ G).1 k φ x).2 hx).2 n w ⟨period_matrix_col0, period_matrix_col1⟩).2.1
  obtain ⟨P, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := o.smooth_dim_one_implies_domain N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (h_frame_closure _)) h0
  obtain ⟨box_power, box_scalar_multiple, -⟩ := (o.gen N O _ (G ∘ ι)).2.2.2 K (algebraMap O K)
  obtain ⟨u, u1, primrec_snd_unpair⟩ := swap ψ ξ H (span_2 (algebraMap O K) (G ∘ ι)) h κ (fun t => (hξ _).2 (h1 t)) (fun t => (hξ _).2 ((mG _).1 (h_frame_closure _))) (fun e => h2 ((hξ _).1 e))
    (fun t => h3 _ ((mG _).1 (h_frame_closure _))) fun e => h0 (hx.2 (det_update_col_def (G ∘ ι) id κ) ((mG _).2 (box_scalar_multiple _ id κ ▸ (hξ _).1 e)))
  obtain ⟨h₀, v, v0, e'⟩ := clear (A := O) (u * h)
  have n0 : h₀ ∉ P := fun m => by
    obtain ⟨g, g_at_base, g1⟩ := (ev_negation_identity _).1 m
    have := (hξ _).2 ((mG _).1 ((main_composite_result_height_bounds.mem_or_mem (Ideal.span_mono (Set.range_comp_subset_range ι G) g1)).resolve_left fun z => g_at_base (hx.2 g z)))
    rw [e', eval₂_mul, eval₂_mul, eval₂_C] at this
    exact mul_ne_zero (mul_ne_zero u1 fun e => h2 ((hξ _).1 e)) ((map_ne_zero ψ).2 v0) this
  choose g g_at_base g1 using fun j => (ev_negation_identity (G j)).1 (by
    obtain ⟨a, a0, a1⟩ := lift_2 (K := K) (gen (G ∘ ι)) (h₀ * G j) (by
      rw [← box_power, map_mul, e', mul_right_comm, mul_assoc u]
      exact Ideal.mul_mem_right _ _ (height_bound_thue_siegel.scalar_times_span_element_in_ideal primrec_snd_unpair (h3 _ ((mG _).1 (h_frame_closure j)))))
    exact (field_extension_valuation_closure.mem_or_mem ((field_extension_valuation_closure.mem_or_mem ((ev_negation_identity _).2 ⟨1, by simp, by rwa [one_mul]⟩)).resolve_left fun z => a0 (existence_of_t_and_pi a z))).resolve_left n0)
  refine ⟨ι, κ, ∏ j, g j, fun j => Ideal.mem_of_dvd _ (mul_dvd_mul_right (Finset.dvd_prod_of_mem g (Finset.mem_univ j)) _) (g1 j), ?_⟩
  rw [eval₂_mul, eval₂_prod]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => g_at_base j) h0
end ideal_saturation_main_theorems.F
