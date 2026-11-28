import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2

-- Apply the integral test to the original real function, rescaling its integral.
open Real Set MeasureTheory in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2.H2 := by
  intro C c e _ hc he
  have h : 0 < log 4 := by positivity
  refine (AntitoneOn.summable_of_integrableOn_Ioi_zero
    (f := fun x ↦ exp (-c * (x * log 4) ^ e)) ?_ ?_ (fun _ _ ↦ (exp_pos _).le)).mul_left C
  · intro x hx y _ hxy
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (rpow_le_rpow (mul_nonneg hx h.le) (mul_le_mul_of_nonneg_right hxy h.le) he.le)
      (neg_nonpos.mpr hc.le))
  · rw [integrableOn_Ioi_comp_mul_right_iff (fun x ↦ exp (-c * x ^ e)) 0 h, zero_mul]
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) he hc
