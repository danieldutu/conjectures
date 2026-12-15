import Scan
namespace Packing.Scan
theorem enterOK : testScan entry [(0,0)] cert = true := by native_decide
theorem stepOK : testScan step cert cert = true := by native_decide
theorem evenOK : testScan even cert [] = true := by native_decide
theorem oddOK : testScan odd cert [] = true := by native_decide
end Packing.Scan
