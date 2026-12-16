import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck049OKc7056 : Span terminate 7056 7080:=spanProof terminate 7056 24 (by decide +kernel)
theorem OysterDeck049OKc7080 : Span terminate 7080 7104:=spanProof terminate 7080 24 (by decide +kernel)
theorem OysterDeck049OKc7104 : Span terminate 7104 7128:=spanProof terminate 7104 24 (by decide +kernel)
theorem OysterDeck049OKc7128 : Span terminate 7128 7152:=spanProof terminate 7128 24 (by decide +kernel)
theorem OysterDeck049OKc7152 : Span terminate 7152 7176:=spanProof terminate 7152 24 (by decide +kernel)
theorem OysterDeck049OKc7176 : Span terminate 7176 7200:=spanProof terminate 7176 24 (by decide +kernel)
theorem OysterDeck049OK : Span terminate 7056 7200:=(spanJoin (spanJoin OysterDeck049OKc7056 (spanJoin OysterDeck049OKc7080 OysterDeck049OKc7104)) (spanJoin OysterDeck049OKc7128 (spanJoin OysterDeck049OKc7152 OysterDeck049OKc7176)))
end K3.Oyster
